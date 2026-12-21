"""Independent geometry and min-max tests for PI521. Integer cells here are
a test of the bookkeeping, not physical scattering or a spectral enclosure.
"""
import os
for key in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS',
            'BLIS_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[key]='1'
from functools import lru_cache
from itertools import combinations
from random import Random
import numpy as np
if not __debug__:
    raise RuntimeError("run without -O")
W=12
ALL=frozenset((x,y) for x in range(W) for y in range(W))

def near(p):
    x,y=p
    return {(x-1,y),(x+1,y),(x,y-1),(x,y+1)}&ALL

def comp(D,x):
    out={x}
    fringe={x}
    while fringe:
        fringe=set().union(*(near(p) for p in fringe)) & (D-out)
        out.update(fringe)
    return frozenset(out)

def cells(coords):
    x,y,X,Y=coords
    return frozenset((i,j) for i in range(x,X) for j in range(y,Y))

def components(D):
    rem=set(D)
    while rem:
        c=comp(D,next(iter(rem)))
        rem.difference_update(c)
        yield c

@lru_cache(None)
def counts(D):
    if not D:return (0,)*5
    # Dirichlet degrees of freedom must have a whole star inside D.
    # A cell-center stencil would couple two adjacent subdomains.
    pts=sorted((x,y) for x,y in D
        if {(x-1,y),(x,y-1),(x-1,y-1)} <= D)
    if not pts:return (0,)*5
    lap=np.array([[4*(p==q)-int(p in near(q)) for q in pts] for p in pts],float)
    vals=np.linalg.eigvalsh(lap)
    return tuple(int((vals<=t+1e-8).sum()) for t in (1.731,2.947,4.081,5.31,7.7))

def addc(*ds):
    return tuple(sum(ss) for ss in zip(*(counts(x) for x in ds)))

def dom(a,b):
    return all(x>=y for x,y in zip(a,b))

def case(codes,family,stats):
    objs=[cells(c) for c in codes]
    copy=[frozenset().union(*(objs[i] for i in mem)) for mem in family]
    for mem in family:
        for i,j in combinations(mem,2):
            a,b,c,d=codes[i]
            u,v,x,y=codes[j]
            assert c<u or x<a or d<v or y<b
    @lru_cache(None)
    def model(T):
        present=set().union(*(family[i] for i in T))
        common=set.intersection(*(family[i] for i in T))
        H=ALL-comp(ALL-frozenset.union(*(copy[i] for i in T)),(0,0))
        B=frozenset().union(*(objs[j] for j in common))
        common_area=frozenset.intersection(*(copy[i] for i in T))
        R=H-common_area
        assert B<=common_area<=H
        return present,common,H,B,R

    def tree(T,path):
        ids,shared,H,B,R=model(T)
        stats[0]+=1
        assert all(g.isdisjoint(R) for g in path)
        if len(T)==1:
            assert not R
            return 0
        stats[1]+=int(len(H-B)>len(R))
        stats[2]+=int(len(list(components(R)))>1)
        assert dom(counts(H),addc(B,R))
        # Exposed split. A fresh random geometry per run, all eligible first splits.
        seen=False
        hmax=0
        for i in sorted(ids-shared):
            only=objs[i]-frozenset().union(*(objs[q] for q in ids-{i}))
            out=ALL-H
            p=next((v for v in sorted(only) if near(v)&out),None)
            if p is None:continue
            seen=True
            keep=frozenset(j for j in T if i in family[j])
            drop=T-keep
            for sub in (keep,drop):
                _,_,Hs,Bs,Rs=model(sub)
                assert Bs>=B and Hs<=H and Rs<=R
                if Hs!=H:
                    g=comp(H-Hs,min(H-Hs))
                    assert dom(counts(H),addc(g,Hs))
                    stats[3]+=1
                else:
                    assert sub==keep and i not in shared
                    g=comp(H-model(drop)[2],p)
                    assert g<=objs[i] and objs[i]<=Bs
                    assert dom(counts(Bs),addc(g,B))
                    stats[4]+=1
                assert g<=R-Rs and all(g.isdisjoint(t) for t in path)
                assert dom(counts(R),addc(g,Rs))
                assert all(a-b>=c-d+e for a,b,c,d,e in zip(
                    counts(H),counts(B),counts(Hs),counts(Bs),counts(g)))
                hmax=max(hmax,1+tree(sub,path+(g,)))
            if path:break
        assert seen
        assert (1<<hmax)>=len(T)
        return hmax
    tree(frozenset(range(len(family))),())

if __name__=='__main__':
    stats=[0]*5
    ring=[(1,3,3,10),(8,2,10,9),(2,1,9,4),(2,7,9,11),(4,5,6,6)]
    case(ring,[{0,1,4},{2,3,4},{4},{0,4},{2,4}],stats)
    case([(1,1,11,11),(2,2,9,9),(4,3,6,6)], [{0},{1},{2},set()],stats)
    case([(1,1,3,4),(4,1,6,4),(7,1,11,4)],
         [set(s) for j in range(4) for s in combinations(range(3),j)],stats)
    rng=Random(521)
    for rep in range(60):
        ends=[rng.sample(range(1,11),10) for _ in range(2)]
        codes=[]
        for i in range(0,10,2):
            x,X=sorted(ends[0][i:i+2])
            y,Y=sorted(ends[1][i:i+2])
            codes.append((x,y,X,Y))
        case(codes,[{i} for i in range(5)]+[set()],stats)
    case([(1,1,8,8),(3,2,9,7)], [{0},{1}],stats)
    assert min(stats)>0
    # Rectangles scaled so the first three eigenvalues are 2,5,5.
    levels=sorted(i*i+j*j for i in range(1,5) for j in range(1,5))
    assert levels[:3]==[2,5,5] and sum(v<5 for v in levels)==1
    assert sum(v<=5 for v in levels)==3
    # Componentwise minimum can be strictly better than a minimum after summing.
    from math import ceil
    cap=lambda a,n:max(0,min(ceil(a)-1,n//3))
    assert cap(1,2)==0 and cap(2,6)==1
    assert cap(2,6)+cap(5,3)<cap(7,9)
    print('PI521 tested nodes, partial common area, split regions, strict drops, unchanged hull:',stats)
    print('spectral comparison cache:',counts.cache_info())
    print('PI521 PASS, finite geometry and min-max diagnostics only.')
