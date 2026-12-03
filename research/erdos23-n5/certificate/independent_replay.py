"""Independent evaluation of the saved cuts, without reading generated row tables.
Requires python-igraph and numpy; the reference implementation uses VF2 to
match each observed root labeling and obtains automorphisms from igraph.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
import argparse
import json
import pickle
import tarfile

import igraph as ig
import numpy as np


class PrimitiveUnpickler(pickle.Unpickler):
    def find_class(self,module,name):
        raise ValueError('only primitive serialized types are permitted')


def graphs(path,n):
    es=list((i,j) for j in range(n) for i in range(j))
    for s in (path/f'g{n}').read_bytes().splitlines():
        assert s[0]==63+n
        bits=''.join(f'{c-63:06b}' for c in s[1:])
        yield ig.Graph(n=n,edges=[edge for edge,bit in zip(es,bits) if bit=='1'])


def key(g):
    canon=g.permute_vertices(g.canonical_permutation())
    return tuple(sorted(canon.get_edgelist()))


def project(path,n,counts):
    indices={key(g):i for i,g in enumerate(graphs(path,n-1))}
    result=[0]*len(indices)
    for g,weight in zip(graphs(path,n),counts,strict=True):
        if weight:
            for i in range(n):
                sub=g.induced_subgraph([j for j in range(n) if j!=i])
                result[indices[key(sub)]]+=weight
    assert sum(result)==n*sum(counts)
    return result


def evaluate(path,k,q,record):
    n=k+2
    roots=list(graphs(path,k))
    index={key(g):i for i,g in enumerate(roots)}
    @lru_cache(None)
    def match(root_edges):
        g=ig.Graph(n=k,edges=root_edges); t=index[key(g)]
        ok,forward,_=g.isomorphic_vf2(roots[t],return_mapping_12=True)
        assert ok
        return t,tuple(forward)

    weights=[Counter() for _ in roots]
    for g,w in zip(graphs(path,n),q,strict=True):
        if not w:continue
        # Only oriented edges contribute to the numerator. Each unordered
        # pair has the same weight after conditioning on its complement.
        for a,b in g.get_edgelist():
            rr=[u for u in range(n) if u!=a and u!=b]
            labels={u:i for i,u in enumerate(rr)}
            es=tuple(sorted((labels[u],labels[v]) for u,v in g.get_edgelist()
                            if u in labels and v in labels))
            t,perm=match(es)
            def profile(u):
                return sum(1<<perm[labels[v]] for v in g.neighbors(u) if v in labels)
            weights[t][tuple(sorted((profile(a),profile(b))))]+=w
    rules={t:set(sides) for t,sides in record['rules']}
    total=Fraction(0)
    for t,g in enumerate(roots):
        if not weights[t]:continue
        autos=np.array(g.get_isomorphisms_vf2(g),dtype=np.int64)
        @lru_cache(None)
        def colors(mask):
            profiles=np.zeros(len(autos),dtype=np.int64)
            for i in range(k):
                if mask>>i&1:profiles+=1<<autos[:,i]
            return np.isin(profiles,list(rules[t]))
        raw=sum(int(np.sum(colors(a)==colors(b)))*value for (a,b),value in weights[t].items())
        total+=Fraction(raw,len(autos))
    result=total/(sum(q)*comb(n,2))
    assert result==Fraction(record['achieved_cost']), (result,record['achieved_cost'])
    print(f'{k} roots: {result} < 52/625: {result<Fraction(52,625)}',flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('directory',type=Path);p.add_argument('archive',type=Path);p.add_argument('result',type=Path)
    a=p.parse_args();rec=json.loads(a.result.read_text())
    with tarfile.open(a.archive) as tar:
        dual=PrimitiveUnpickler(tar.extractfile('anc/horn_dual.pkl')).load()
    n=sum(1 for _ in graphs(a.directory,10))
    q=[max(0,round(x*rec['state_scale'])) for x in dual['x'][:n]]
    assert sum(q)==rec['mass']
    for k in (8,7):
        evaluate(a.directory,k,q,rec[str(k)])
        if k==8:q=project(a.directory,10,q)
