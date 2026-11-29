"""Search for an exact contradiction to ordered monochromatic density >= 52/625.
Each row is necessary independently for a putative counterexample. For a fixed
root type, its integer orbit multiplicity therefore cancels. Every PSD witness
uses integer profile values. Floating point is used only to select witnesses.
"""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.optimize import linprog
from threadpoolctl import threadpool_limits

TARGET_N, TARGET_D = 52, 625


class RootBlock:
    def __init__(self, records, states):
        self.h = records[:, 0].astype(np.int32)
        profiles, idx = np.unique(records[:, 2:4], return_inverse=True)
        self.profiles = profiles
        self.n = len(profiles)
        self.a, self.b = idx.reshape(-1, 2).T
        self.total, self.edges = records[:, 4:6].astype(np.int64).T
        self.pairs = self.a*self.n+self.b
        self.states = states

    def coefficients(self, kind, vector):
        z = np.asarray(vector, dtype=np.int64)
        if kind == 'cut':
            c = TARGET_D*self.edges*(z[self.a] == z[self.b])-TARGET_N*self.total
        elif kind == 'moment':
            c = self.total*z[self.a]*z[self.b]
        else:
            raise ValueError(kind)
        # A sort-free exact scatter. Numpy bincount(weights=...) uses floats.
        out = np.zeros(self.states, dtype=np.int64)
        np.add.at(out,self.h,c)
        return out

    def separate(self, x, rng, all_cuts=False):
        mass = self.total @ x[self.h]
        if mass < 1e-9:
            return
        def matrix(count):
            m = np.bincount(self.pairs,weights=count*x[self.h],
                            minlength=self.n**2).reshape(self.n,self.n)
            return (m+m.T)/2/mass
        full = matrix(self.total)
        eigen, basis = np.linalg.eigh(full)
        for j in np.where(eigen < -1e-7)[0][:4]:
            v = basis[:,j]
            yield 'moment', np.rint(64*v/max(abs(v))).astype(int)
        edges = matrix(self.edges)
        m = edges.copy()
        np.fill_diagonal(m,0)
        # Simultaneous independent single-vertex descent, including one sign
        # vector initialized by the smallest-eigenvalue direction.
        spins = rng.choice([-1,1],size=(48,self.n))
        spins[0] = np.where(np.linalg.eigh(m)[1][:,0] > 0,1,-1)
        for _ in range(2*self.n+12):
            gain = spins*(spins@m)
            i = gain.argmax(axis=1)
            rows = np.flatnonzero(gain[np.arange(len(spins)),i] > 1e-12)
            if len(rows)==0:
                break
            spins[rows,i[rows]] *= -1
        scores = (edges.sum()+np.einsum('ij,ij->i',spins@edges,spins))/2
        for j in np.argsort(scores)[:2]:
            if all_cuts or scores[j] < TARGET_N/TARGET_D-1e-8:
                yield 'cut', (spins[j]==spins[j,0]).astype(int)


def prepare(path,k):
    samples = np.fromfile(path/f'rows{k}',dtype='<u4').reshape(-1,6)
    samples = samples[np.argsort(samples[:,1],kind='stable')]
    states = len((path/f'g{k+2}').read_text().splitlines())
    return [RootBlock(part,states) for part in np.split(samples,
        np.flatnonzero(np.diff(samples[:,1]))+1)]


def edge_counts(path,n):
    edges = np.array([sum((c-63).bit_count() for c in s[1:]) for s in
                      (path/f'g{n}').read_bytes().splitlines()],dtype=np.int64)
    return edges


def run(path,k,iterations,lo,hi,output):
    threadpool_limits(1)
    rng=np.random.default_rng(20261129)
    blocks = prepare(path,k)
    edges=edge_counts(path,k+2)
    pairs=(k+2)*(k+1)//2
    rows=[]; descriptions=[]; seen=set()
    def insert(c,desc):
        key=json.dumps(desc,separators=(',',':'))
        if key in seen:return
        seen.add(key)
        rows.append(sparse.csr_matrix(c/max(1,np.max(abs(c)))))
        descriptions.append(desc)
    insert(625*edges-lo*pairs,{'band':'lower','oriented':lo})
    insert(hi*pairs-625*edges,{'band':'upper','oriented':hi})
    x=np.ones(len(edges))/len(edges)
    if output.exists():
        saved=json.loads(output.read_text())
        if saved['k']!=k or saved['band']!=[lo,hi]:
            raise ValueError('incompatible checkpoint')
        for row in saved['witnesses'][2:]:
            t,kind,z=row
            insert(blocks[t].coefficients(kind,z),row)
    for it in range(iterations):
        matrix=sparse.vstack(rows,format='csr')
        # Minimize a common relaxation, including the band inequalities.
        aub=sparse.hstack((-matrix,-np.ones((len(rows),1))),format='csr')
        res=linprog(np.r_[np.zeros(len(edges)),1.],A_ub=aub,b_ub=np.zeros(len(rows)),
                    A_eq=[np.r_[np.ones(len(edges)),0.]],b_eq=[1.],
                    bounds=[(0,None)]*len(edges)+[(None,None)],method='highs')
        if not res.success:raise RuntimeError(res.message)
        x=res.x[:-1]
        if it%5==0 or res.fun>1e-8:print(it,len(rows),res.fun,flush=True)
        record={'k':k,'band':[lo,hi],'witnesses':descriptions,'floating_gap':res.fun}
        if res.fun>1e-8:
            # Convert the linear-program dual to a checkable nonnegative integer
            # combination of raw rows. Check every column with integer arithmetic.
            cert=[]
            for desc,weight in zip(descriptions,-res.ineqlin.marginals):
                if weight<1e-15:continue
                if desc==descriptions[0]:c=625*edges-lo*pairs
                elif desc==descriptions[1]:c=hi*pairs-625*edges
                else:
                    t,kind,z=desc
                    c=blocks[t].coefficients(kind,z)
                cert.append((desc,c,weight/max(1,np.max(abs(c)))))
            for scale in (10**9,10**12,10**15,10**18):
                total=np.zeros(len(edges),dtype=object); comb=[]
                for desc,c,weight in cert:
                    m=round(scale*weight)
                    if m:
                        total+=c.astype(object)*m;comb.append([desc,m])
                if max(total)<0:
                    record['integer_certificate']=comb
                    record['largest_column']=int(max(total))
                    print('EXACT',len(comb),max(total),flush=True)
                    break
            output.write_text(json.dumps(record))
            return
        old=len(rows)
        for t,block in enumerate(blocks):
            for kind,z in block.separate(x,rng):
                c=block.coefficients(kind,z)
                if c@x < -1e-9*max(1,np.max(abs(c))):
                    insert(c,[t,kind,z.tolist()])
        if len(rows)==old:
            print('no separating rule found',flush=True)
            output.write_text(json.dumps(record))
            return
        if it%5==0:
            output.write_text(json.dumps(record))
    output.write_text(json.dumps(record))

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('directory',type=Path); parser.add_argument('k',type=int)
    parser.add_argument('output',type=Path);parser.add_argument('--iterations',type=int,default=200)
    parser.add_argument('--lo',type=int,default=156);parser.add_argument('--hi',type=int,default=198)
    args=parser.parse_args()
    run(args.directory,args.k,args.iterations,args.lo,args.hi,args.output)
