"""Evaluate both fitted rule collections exactly on in-band 25-vertex K_{a,b}
and five-cycle blow-ups, with isolated vertices. Candidate discovery uses
floating point; the reported worst example is re-evaluated with Python ints.
"""
from math import comb, factorial
from fractions import Fraction
from functools import lru_cache
from itertools import product
from pathlib import Path
import argparse,json
import numpy as np
from independent_replay import graphs,key,ig
from search_bound import prepare
from threadpoolctl import threadpool_limits

def comps(n,d):
    if d==1:yield (n,);return
    for a in range(n+1):
        for rest in comps(n-a,d-1):yield (a,)+rest

def scores(path,k,rec):
    blocks=prepare(path,k);roots=list(graphs(path,k))
    r={t:set(v) for t,v in rec[str(k)]['rules']}
    out=np.zeros(blocks[0].states,dtype=np.int64)
    for t,(b,g) in enumerate(zip(blocks,roots,strict=True)):
        z=np.array([int(v) in r.get(t,set()) for v in b.profiles])
        votes=b.edges*(z[b.a]==z[b.b])
        np.add.at(out,b.h,votes*(factorial(k)//g.count_automorphisms()))
    return out

def features(path,k,edges,d,rec):
    sz=k+2
    index={key(g):i for i,g in enumerate(graphs(path,sz))}
    score=scores(path,k,rec)
    terms=[]; coeff=[]
    for parts in comps(sz,d):
        group=[i for i,count in enumerate(parts) for _ in range(count)]
        E=[(a,b) for a in range(sz) for b in range(a+1,sz) if (group[a],group[b]) in edges]
        num=int(score[index[key(ig.Graph(n=sz,edges=E))]])
        if not num:continue
        multinomial=factorial(sz)
        for v in parts:multinomial//=factorial(v)
        terms.append(parts)
        coeff.append(num*multinomial)
    return np.asarray(terms),np.asarray(coeff),25**sz*comb(sz,2)*factorial(k)

def family(path,d,edges,rec):
    def canonical(ps):
        if d==3:return ps[0]<=ps[1]
        cycle=ps[:5]
        return cycle==min(v[i:]+v[:i] for v in (cycle,cycle[::-1]) for i in range(5))
    candidates=[ps for ps in comps(25,d) if canonical(ps)
                and 78<=sum(ps[a]*ps[b] for a,b in edges)<=99]
    sizes=np.array(candidates)
    features_by_k=[features(path,k,edges,d,rec) for k in (7,8)]
    result=[]
    for term,coeff,den in features_by_k:
        vals=[]
        for chunk in np.array_split(sizes,max(1,len(sizes)//64)):
            bases=np.prod(chunk[:,None,:].astype(float)**term[None,:,:],axis=2)
            vals.extend((bases@(coeff.astype(float)/float(den))).tolist())
        result.append(vals)
    best=int(np.argmax(np.min(result,axis=0)))
    ps=candidates[best];exact=[]
    for term,coeff,den in features_by_k:
        total=0
        for ex,c in zip(term,coeff):
            z=int(c)
            for size,e in zip(ps,ex):z*=size**int(e)
            total+=z
        exact.append(Fraction(total,den))
    return dict(cases=len(candidates),sizes=ps,edges=sum(ps[a]*ps[b] for a,b in edges),
                seven=str(exact[0]),eight=str(exact[1]),
                decimals=list(map(float,exact)),both_above=all(v>Fraction(52,625) for v in exact))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('path',type=Path);p.add_argument('rules',type=Path)
    p.add_argument('out',type=Path);a=p.parse_args();r=json.loads(a.rules.read_text())
    threadpool_limits(1)
    output={}
    for name,d,edges in [('bipartite',3,{(0,1)}),('cycle',6,{(0,1),(1,2),(2,3),(3,4),(0,4)})]:
        output[name]=family(a.path,d,edges,r)
        print(name,output[name],flush=True)
    a.out.write_text(json.dumps(output,indent=2)+'\n')
