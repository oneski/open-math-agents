"""Exact LP bounds using the two reconstructed averaged cut rows and density."""
from fractions import Fraction as F
from math import comb,factorial
from pathlib import Path
import argparse,json
import numpy as np
from scipy.optimize import linprog
from threadpoolctl import threadpool_limits
from independent_replay import graphs,key
from test_graphs import scores

def run(path,rules,out):
    threadpool_limits(1)
    records=json.loads(rules.read_text())
    small=scores(path,7,records);eight=scores(path,8,records)
    index={key(g):i for i,g in enumerate(graphs(path,9))}
    seven=[];edges=[]
    for g in graphs(path,10):
        s=0
        for i in range(10):
            h=g.induced_subgraph([v for v in range(10) if v!=i])
            s+=int(small[index[key(h)]])
        seven.append(s);edges.append(g.ecount())
    # Deleting a uniform vertex lifts the k=7 coefficient to order ten.
    den=factorial(8)*comb(10,2)
    assert den==10*factorial(7)*comb(9,2)
    a,b,e=map(np.asarray,(seven,eight,edges))
    n=len(e)
    A=np.array([np.r_[-a/den,1.],np.r_[-b/den,1.],np.r_[e/45,0],np.r_[-e/45,0]])
    res=linprog(np.r_[np.zeros(n),-1.],A_ub=A,b_ub=[0,0,198/625,-156/625],
                A_eq=[np.r_[np.ones(n),0]],b_eq=[1],bounds=[(0,None)]*n+[(None,None)])
    assert res.success
    w={int(i):F(float(res.x[i])).limit_denominator(10**9) for i in np.flatnonzero(res.x[:-1]>1e-9)}
    # Convert support to rational solution by solving active equalities. Do not
    # trust floating denominators returned by rational approximation alone.
    ids=list(w)
    from sympy import Matrix,Rational
    equations=[[1]*len(ids)];targets=[1]
    if abs((a-b)@res.x[:-1]/den)<1e-8 and len(ids)>1:
        equations.append([int(a[i]-b[i]) for i in ids]);targets.append(0)
    for threshold in [156,198]:
        if abs(e@res.x[:-1]/45-threshold/625)<1e-8 and len(ids)>1:
            equations.append([int(e[i]) for i in ids]);targets.append(Rational(45*threshold,625))
    sol=Matrix(equations).gauss_jordan_solve(Matrix(targets))[0]
    w={i:F(str(x)) for i,x in zip(ids,sol)}
    assert sum(w.values())==1 and min(w.values())>=0
    density=sum(x*int(e[i]) for i,x in w.items())/45
    assert F(156,625)<=density<=F(198,625)
    values=[sum(x*int(arr[i]) for i,x in w.items())/den for arr in [a,b]]
    # A rational dual bound is independently recomputed on every column.
    y=F(float(-res.ineqlin.marginals[0])).limit_denominator(10**8)
    price=F(float(res.ineqlin.marginals[2]-res.ineqlin.marginals[3])).limit_denominator(10**8)
    assert 0<=y<=1
    cap=max(y*F(int(i),den)+(1-y)*F(int(j),den)+price*F(int(m),45)
            for i,j,m in zip(a,b,e))
    upper=cap-min(price*F(156,625),price*F(198,625))
    assert min(values)<=upper
    ls=(path/'g10').read_text().splitlines()
    data=dict(lower=str(min(values)),upper=str(upper),lower_decimal=float(min(values)),
              upper_decimal=float(upper),density=str(density),costs=list(map(str,values)),
              dual_weight=str(y),density_price=str(price),
              support=[dict(index=i,graph6=ls[i],weight=str(w[i])) for i in ids])
    print(data,flush=True);out.write_text(json.dumps(data,indent=2)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('directory',type=Path)
    p.add_argument('rules',type=Path);p.add_argument('result',type=Path)
    a=p.parse_args();run(a.directory,a.rules,a.result)
