"""Column generation for the finite rooted-cut certificate search.

Uses the search_bound coefficient convention. A positive restricted LP gap is
reported as a certificate only if a nonnegative integer combination is strictly
negative on all graph states in exact arithmetic.
"""
import argparse
import json
from math import comb
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.optimize import linprog
from threadpoolctl import threadpool_limits
from search_bound import prepare,edge_counts

def run(path,k,output,limit,lo,hi):
    threadpool_limits(1)
    rng=np.random.default_rng(4378)
    blocks=prepare(path,k)
    edges=edge_counts(path,k+2); n=len(edges); pairs=comb(k+2,2)
    rows=[]; desc=[]; seen=set(); norms=[]
    def insert(c,d):
        key=json.dumps(d,separators=(',',':'))
        if key in seen:return
        seen.add(key);norm=max(1,max(abs(c)))
        rows.append(sparse.csr_matrix(c/norm));desc.append(d);norms.append(int(norm))
    def raw(d):
        if d=='lo':return 625*edges-lo*pairs
        if d=='hi':return hi*pairs-625*edges
        t,kind,z=d
        return blocks[t].coefficients(kind,z)
    def save(state,witness=None,result=None):
        rec=dict(k=k,band=[lo,hi],active=state.tolist(),witnesses=desc)
        if witness is not None:rec.update(integer_certificate=witness,largest_column=result)
        tmp=output.with_suffix('.tmp');tmp.write_text(json.dumps(rec));tmp.replace(output)
    insert(raw('lo'),'lo');insert(raw('hi'),'hi')
    active=np.unique(np.r_[0,n-1,rng.choice(n,120,replace=False)])
    if output.exists():
        prev=json.loads(output.read_text());assert prev['band']==[lo,hi] and prev['k']==k
        active=np.array(prev['active'])
        for d in prev['witnesses']:insert(raw(d),d)
    for step in range(limit):
        A=sparse.vstack(rows,format='csr')
        sub=A[:,active]
        res=linprog(np.r_[np.zeros(len(active)),1.0],
            A_ub=sparse.hstack((-sub,-np.ones((len(rows),1))),format='csr'),
            b_ub=np.zeros(len(rows)),A_eq=[np.r_[np.ones(len(active)),0.]],b_eq=[1.],
            bounds=[(0,None)]*len(active)+[(None,None)],method='highs')
        if not res.success:raise RuntimeError(res.message)
        lam=np.maximum(-res.ineqlin.marginals,0.)
        allcost=np.ravel(A.T@lam)
        print(step,'active',len(active),'rows',len(rows),'restricted gap',res.fun,
              'full worst column',allcost.max(),flush=True)
        if allcost.max() < -1e-10:
            for scale in (10**9,10**12,10**15,10**18):
                value=np.zeros(n,dtype=object);witness=[]
                for d,norm,l in zip(desc,norms,lam):
                    m=round(scale*l/norm)
                    if m:
                        value+=m*raw(d).astype(object); witness.append([d,m])
                if max(value)<0:
                    save(active,witness,int(max(value)));print('EXACT',max(value),flush=True);return
        if res.fun>1e-7:
            order=np.argsort(allcost)[::-1];fresh=np.setdiff1d(order[:80],active)
            if not fresh.size:raise RuntimeError('positive gap but no valid pricing pivot')
            active=np.union1d(active,fresh)
        else:
            x=np.zeros(n);x[active]=res.x[:-1];old=len(rows)
            for t,b in enumerate(blocks):
                for kind,z in b.separate(x,rng):
                    d=[t,kind,z.tolist()]
                    if json.dumps(d,separators=(',',':')) in seen:continue
                    c=raw(d)
                    if c@x < -1e-9*max(1,max(abs(c))):insert(c,d)
            if len(rows)==old:
                save(active);print('no separating row found',flush=True);return
        if step%3==0:save(active)
    save(active)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('directory',type=Path);p.add_argument('k',type=int);p.add_argument('output',type=Path)
    p.add_argument('--iterations',type=int,default=200);p.add_argument('--lo',type=int,default=156)
    p.add_argument('--hi',type=int,default=198)
    a=p.parse_args();run(a.directory,a.k,a.output,a.iterations,a.lo,a.hi)
