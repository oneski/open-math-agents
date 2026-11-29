"""Check corrected root tables and test a rationalized saved LP state.
Usage: check_state.py DIRECTORY arxiv-source.tar RESULT.json
Dependencies: numpy, scipy, python-igraph, threadpoolctl.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
import json
from math import comb
from pathlib import Path
import pickle
import tarfile

import igraph as ig
import numpy as np
from threadpoolctl import threadpool_limits

from search_bound import prepare,edge_counts,TARGET_N,TARGET_D


class PrimitiveUnpickler(pickle.Unpickler):
    def find_class(self,module,name):
        raise ValueError('certificate must contain primitive values only')


def decode(line):
    n=line[0]-63
    pairs=[(i,j) for j in range(n) for i in range(j)]
    return ig.Graph(n=n,edges=[e for j,e in enumerate(pairs)
                             if (line[1+j//6]-63)&(32>>(j%6))])


def graph_key(g):
    h=g.permute_vertices(g.canonical_permutation())
    return tuple(sorted(h.get_edgelist()))


def project(path,n,counts):
    small=[decode(s) for s in (path/f'g{n-1}').read_bytes().splitlines()]
    index={graph_key(g):i for i,g in enumerate(small)}
    assert len(index)==len(small)
    new=np.zeros(len(small),dtype=np.int64)
    for line,f in zip((path/f'g{n}').read_bytes().splitlines(),counts,strict=True):
        if f:
            g=decode(line)
            for i in range(n):
                h=g.copy()
                h.delete_vertices(i)
                new[index[graph_key(h)]]+=f
    assert new.sum()==counts.sum()*n
    return new


def check_table(path,k,blocks,types):
    edges=edge_counts(path,k+2)
    # Multiply each state's partition identity by k! to stay in integers.
    from math import factorial
    denom=factorial(k)
    total=np.zeros(len(edges),dtype='int64')
    kept=total.copy()
    for block,g in zip(blocks,types,strict=True):
        aut=g.count_automorphisms()
        assert denom%aut==0
        np.add.at(total,block.h,block.total*(denom//aut))
        np.add.at(kept,block.h,block.edges*(denom//aut))
    assert np.all(total==comb(k+2,2)*denom)
    assert np.array_equal(kept,edges*denom)


def check(path,k,counts):
    types=[decode(s) for s in (path/f'g{k}').read_bytes().splitlines()]
    blocks=prepare(path,k)
    check_table(path,k,blocks,types)
    x=counts/counts.sum()
    rng=np.random.default_rng(20261129)
    summary={}
    violated=0
    aggregate=Fraction(0)
    chosen=[]
    for t,block in enumerate(blocks):
        mass=sum(int(a)*int(b) for a,b in zip(block.total,counts[block.h]))
        if not mass:continue
        any_cut=False
        best=None
        for kind,z in block.separate(x,rng,all_cuts=True):
            c=block.coefficients(kind,z)
            val=sum(int(a)*int(b) for a,b in zip(c,counts))
            if kind!='cut':continue
            any_cut |= val < 0
            # E[ordered monochromatic edge | root type=t] for this cut.
            ratio=Fraction(val + TARGET_N*mass,TARGET_D*mass)
            if best is None or ratio<best[0]:best=(ratio,z)
            if not summary or ratio<Fraction(summary['conditional_cost']):
                summary=dict(type=t,cut=[int(a) for a,b in zip(block.profiles,z) if b],
                            conditional_cost=str(ratio),decimal=float(ratio),
                            root_mass=float(Fraction(mass,int(counts.sum())*
                                comb(k+2,2)*types[t].count_automorphisms())))
        assert best is not None
        aggregate+=best[0]*Fraction(mass,int(counts.sum())*comb(k+2,2)*types[t].count_automorphisms())
        chosen.append([t,[int(a) for a,b in zip(block.profiles,best[1]) if b]])
        violated+=int(any_cut)
    return dict(checked_states=len(counts),types=len(types),violated_types=violated,
                strongest_tested=summary, achieved_cost=str(aggregate),
                achieved_decimal=float(aggregate), rules=chosen)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('directory',type=Path);parser.add_argument('archive',type=Path)
    parser.add_argument('result',type=Path)
    a=parser.parse_args()
    threadpool_limits(1)
    with tarfile.open(a.archive) as archive:
        dual=PrimitiveUnpickler(archive.extractfile('anc/horn_dual.pkl')).load()
    lines=(a.directory/'g10').read_bytes().splitlines()
    q=np.array([max(0,round(v*10**12)) for v in dual['x'][:len(lines)]],dtype=np.int64)
    out={'state_scale':10**12,'mass':int(q.sum()),'edge_density':
         float(q@edge_counts(a.directory,10)/q.sum()/45)}
    for k in (8,7):
        out[str(k)]=check(a.directory,k,q)
        print(k,{a:b for a,b in out[str(k)].items() if a!='rules'},flush=True)
        if k==8:q=project(a.directory,10,q)
    a.result.write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__':
    main()
