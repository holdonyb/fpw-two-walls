"""PI519. Exact integer-grid stress tests of the finite-family argument.
No grid is asserted to solve a scattering problem. In particular rectangles
are only geometric models. Python 3.11 -I -B -W error, standard library.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from random import Random
if not __debug__:
    raise RuntimeError("Assertions are required")

def bits(s):
    while s:
        v = s & -s
        yield v.bit_length()-1
        s -= v

def subs(s):
    y = s
    while y:
        yield y
        y = (y-1)&s

def all_sets(obj):
    for n in range(len(obj)+1):
        yield from combinations(obj,n)

def disjoint(a,b):
    x,y,X,Y=a
    u,v,U,V=b
    return X<u or U<x or Y<v or V<y

def audit(rects, family, special=False):
    assert 1<=len(family)<=9 and len(family)==len(set(family))
    assert all(disjoint(rects[i],rects[j]) for d in family for i,j in combinations(d,2))
    for x,y,u,v in rects:
        assert x<u and y<v and x>=1 and y>=1
    W=max(z[2] for z in rects)+2
    H=max(z[3] for z in rects)+2
    domain=(1<<(W*H))-1
    left=sum(1<<(y*W) for y in range(H))
    right=left<<(W-1)
    def expanded(x):
        return ((x<<W)|(x>>W)|((x&~right)<<1)|((x&~left)>>1))&domain
    def component(x,y):
        while (y|(expanded(y)&x))!=y:
            y |= expanded(y)&x
        return y
    closed=[sum(((1<<(X-x))-1)<<(W*j+x) for j in range(y,Y)) for x,y,X,Y in rects]
    @lru_cache(None)
    def at(T):
        mem=[set(family[i]) for i in bits(T)]
        objs=set.union(*mem)
        A=set.intersection(*mem)
        K=0
        for i in objs: K|=closed[i]
        G=component(domain^K,1)
        hull=domain^G
        return objs,A,K,hull,hull.bit_count()-sum(closed[i].bit_count() for i in A)
    stats=[0]*8
    full=(1<<len(family))-1
    # Nearest strict gap, found independently from all nonempty subfamilies.
    gaps=[]
    whole=[]
    for T in subs(full):
        Ht=at(T)[3]
        for S in subs(T):
            hs=at(S)[3]
            assert hs&~Ht==0
            if hs!=Ht:
                gap=Ht^hs
                whole.append(gap.bit_count())
                while gap:
                    blob=component(gap,gap&-gap)
                    gaps.append(blob.bit_count())
                    stats[6]+=1
                    gap^=blob
    if len(family)==1:
        assert at(full)[-1]==0
        return stats
    assert gaps
    gap_min=min(gaps)
    for T in subs(full):
        objs,B,K,hull,budget=at(T)
        stats[0]+=1
        if T.bit_count()==1:
            assert budget==0
            continue
        if hull!=K: stats[1]+=1
        # Only use a face on one noncommon rectangle, touching the unbounded exterior.
        candidates=0
        for j in objs-B:
            others=0
            for u in objs-{j}: others|=closed[u]
            rel=(expanded(domain^hull)&closed[j])&~others
            if not rel:continue
            candidates+=1
            plus=sum(1<<i for i in bits(T) if j in family[i])
            minus=T^plus
            assert plus and minus
            hp=at(plus)[3]
            hm=at(minus)[3]
            assert rel&hm==0 and hm!=hull
            if hp==hull:
                stats[2]+=1
                assert not ((expanded(closed[j])&~closed[j])&hull)
                missing=component(hull^hm,rel&-rel)
                assert missing & ~closed[j]==0
                assert closed[j].bit_count()>=missing.bit_count()>=gap_min
                if closed[j].bit_count()<min(whole):stats[7]+=1
                assert j in at(plus)[1] and j not in B
                if hm&closed[j]:stats[3]+=1
            else: stats[4]+=1
            for child in (plus,minus):
                assert budget-at(child)[-1]>=gap_min
            # Stand-in for a strict physical budget, strictly below every gap.
            alpha=Fraction(2*gap_min-1,2)
            depth=(T.bit_count()-1).bit_length()
            assert depth*gap_min<=budget
            assert depth*alpha<budget
        if not candidates:
            # Shared edges between *distinct* rectangular walls can break
            # analytic exposure. Such families are not used as evidence.
            stats[5]+=1
            assert special
    return stats

def main():
    rng=Random(519)
    totals=[0]*8
    def take(R,T):
        u=audit(R,tuple(tuple(sorted(t)) for t in T))
        for i,x in enumerate(u):totals[i]+=x
    # Nested walls and the empty obstacle. No decrease of the outer hull on
    # the retaining child. Removing it can still leave other walls inside.
    take([(1,1,15,15),(2,2,12,12),(3,3,11,11),(4,4,8,8)],[(),(0,),(1,),(2,),(3,)])
    # Every subset represents a different geometry. A common wall is hidden
    # behind a ring formed by four distinct, pairwise crossing obstacles.
    ring=[(2,1,4,14),(11,2,13,15),(1,3,14,5),(3,10,15,12),(6,6,8,8)]
    take(ring,[(4,), (0,1,4),(2,3,4),(0,4),(1,4),(2,4),(3,4)])
    # Four diagonal contacts seal a bounded complementary cell. No Jordan
    # regularity of the filled hull is needed.
    take([(1,4,4,7),(7,4,10,7),(4,1,7,4),(4,7,7,10)],
         [(),(0,1),(2,3),(0,),(1,)])
    Q=[(1,1,3,3),(4,4,6,6),(7,7,9,9)]
    take(Q,list(all_sets(range(3))))
    # Product geometry saturates the binary exponent for the nonstrict
    # measure-only model. Real Helmholtz gaps are strictly greater.
    assert 2**(12//4)==8 and (12//(4+1))==2
    for rep in range(48):
        def intervals():
            v=list(range(1,17))
            rng.shuffle(v)
            return [sorted(v[i:i+2]) for i in range(0,len(v),2)]
        rects=[(x,y,X,Y) for (x,X),(y,Y) in zip(intervals(),intervals())]
        ok=[t for t in all_sets(range(8)) if all(disjoint(rects[i],rects[j])
                                               for i,j in combinations(t,2))]
        take(rects,rng.sample(ok,rng.randrange(4,9)))
    assert all(totals[i]>0 for i in (0,1,2,3,4,6,7)) and totals[5]==0
    print("subfamilies, hole cases, unchanged +, nested remnants, both shrink,"
          " missed exposure, tested gap components, whole-gap errors:",totals)
    print("PI519 PASS. Geometric tests only. No collision inferred.")
if __name__=='__main__':
    main()
