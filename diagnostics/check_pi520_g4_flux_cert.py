"""PI520. A one-sided exclusion certificate for k=1, d=(1,0), disks (0,+/-11/5), R=1.
Requires python-flint (project venv). All logical comparisons use balls or integers.
No scipy data or files are read. Run without -O, Python 3.11 -I -B -W error.
"""
from functools import lru_cache
from math import comb
from time import perf_counter
import os
for key in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS',
            'BLIS_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[key]='1'
from flint import acb, acb_mat, arb, ctx

ctx.prec = 144
ctx.threads = 1
if not __debug__:
    raise RuntimeError("Enclosure checks require assertions")

I = acb(0,1)
R = arb
Z = acb
P = 48
M = 18
C = R(11)/5
PLAN = tuple(range(-P,P+1))
A = [abs(n)+1 for n in PLAN]

def h(n,r):
    return Z(r.bessel_j(n), r.bessel_y(n))

def sign(n):
    return -1 if n<0 and n%2 else 1

def hu(n,r):
    return (2/(R.pi()*r)).sqrt() * (abs(R(n*n)-R(1)/4)/r).exp()

def enclosures():
    # Scaled all-r orders for n>=1 use D_n = 2^(n-1) (n-1)!.
    assert hu(0,R(1)) < 2 and hu(1,R(1)) < 2
    assert hu(0,R(12)/5) < 1 and hu(1,R(12)/5) < 1
    assert abs(h(1,R(1))) > abs(h(0,R(1))) and abs(h(0,R(1))) > R(7)/10
    assert abs(h(2,R(1))) > R(8)/5
    assert R(1).exp()<3 and 3*(R(1)/4).exp()<4
    assert R(2).bessel_j(0)>R(1)/5
    assert R(2).bessel_j(1)>R(1)/2

def solve():
    # At top disk bottom index -j is the reflection of top index j.
    hh=[h(n,R(1)) for n in range(P+1)]
    cc=[h(n,2*C)*I**n for n in range(2*P+1)]
    proj=[sign(n)*R(1).bessel_j(abs(n)) for n in PLAN]
    mat=acb_mat([[int(n==j)+proj[i]*cc[abs(j+n)]*sign(-j)/hh[abs(j)]
                  for j in PLAN] for i,n in enumerate(PLAN)])
    b=acb_mat([[-I**n*proj[i]] for i,n in enumerate(PLAN)])
    inv=mat.inv()
    x=inv*b
    cols=[sum(A[i]*abs(inv[i,j]) for i in range(len(A)))/A[j] for j in range(len(A))]
    coeff={n:x[i,0] for i,n in enumerate(PLAN)}
    norm=sum((abs(n)+1)*abs(a) for n,a in coeff.items())
    print('finite inverse, solution l1(w) upper',max(float(v.upper()) for v in cols),float(norm.upper()))
    assert all(y < 40 for y in cols) and norm<8
    assert all(u.real.is_finite() and u.imag.is_finite() for u in coeff.values())
    # True cross-mode matrix T and incidence g, w_n=1+|n|.
    # For |n|>P the ratio of regular Bessels at 1 and 2 is at most 5*2^-|n|.
    # For |j|>P, source propagation to r>=12/5 costs <=40*2^-|j|.
    # Low to high uses <=20 uniformly. Sum_{n in Z} w_n 2^-|n|=7.
    tail_w=R(2)*(P+3)/2**P
    lo_hi=5*20*tail_w
    hi_all=5*7*40/(R(2)**(P+1)*(P+2))
    eps=lo_hi+hi_all
    # |J_n(1)|<=2^-|n|.
    error=40*(tail_w+eps*norm)/(1-40*eps)
    print('full coefficient validation, bound',error)
    assert 40*eps < 1 and error<R(6)/10**9
    drop=sum((abs(n)+1)*abs(a) for n,a in coeff.items() if abs(n)>M)
    print('discarded l1(w)',drop)
    return {n:coeff[n]/(sign(n)*hh[abs(n)]) for n in range(-M,M+1)}, error+drop



def radial(r,b):
    x,y=h(0,r),h(1,r)
    yield x
    yield y
    for n in range(1,b):
        x,y=y,(2*n/r)*y-x
        yield y

@lru_cache(None)
def maj_eval(eighth):
    r=R(eighth)/8
    hh=[hu(0,r),hu(1,r)]
    for n in range(1,M+4):
        q,b=hh[-2:]
        hh.append((q+2*n*b/r).upper())
    return tuple(sum(abs(a[n])*sum(comb(l,i)*hh[abs(n+l-2*i)]
            for i in range(l+1)) for n in a)/2**l for l in range(4))

def majors(lo):
    # One center at a time. Select a smaller discrete endpoint.
    for v in (200,160,128,96,80,64,48,40,32,24,20,16,14,12,11,10,9,8):
        if lo>=R(v)/8:
            return maj_eval(v)
    raise ValueError(str(lo))

def data(x,y,delta):
    # Spatial derivative bounds on the box using its enclosing disk.
    u=I*x
    u=u.exp()
    ux,uy,uxx,uxy=I*u,Z(0),-u,Z(0)
    major=[R(1) for _ in range(4)]
    for s in (1,-1):
        yy=y-s*C
        r=(x*x+yy*yy).sqrt()
        if not r-delta>=1:
            return None
        major=[v+b for v,b in zip(major,majors(r-delta))]
        # With negative signed orders, D_- h_n=h_{n-1}, D_+ h_n=-h_{n+1}.
        # Use reflection of y at the lower circle rather than changing a_n.
        e=Z(x,s*yy)/r
        t=Z(1)
        b={}
        for n,value in enumerate(radial(r,M+2)):
            b[n]=value*t
            if n:b[-n]=sign(-n)*value*t.conjugate()
            t=t*e
        z=[sum(a[j]*b[j+k] for j in a) for k in range(-2,3)]
        u+=z[2]
        ux+=(z[1]-z[3])/2
        uy+=s*I*(z[1]+z[3])/2
        uxx+=(z[0]-2*z[2]+z[4])/4
        uxy+=s*I*(z[0]-z[4])/4
    j=(u.conjugate()*ux).imag
    jx=(u.conjugate()*uxx).imag
    jy=(uy.conjugate()*ux+u.conjugate()*uxy).imag
    m0,m1,m2,m3=major
    err=(m0+m1+trunc)*trunc
    return j,jx,jy,(3*m1*m2+m0*m3)/2,err

# x,y are cell centers, dx,dy half widths. No binary64 arithmetic in acceptance.
def lower(x,y,dx,dy):
    delta2=dx*dx+dy*dy
    res=data(x,y,delta2.sqrt())
    if res is None:return None
    j,jx,jy,half_hess,err=res
    return (j-dx*abs(jx)-dy*abs(jy)-delta2*half_hess-err).lower()

def line(x):
    global leaves
    x=R(x)/10
    dx=R(0)
    st=[(R(27)/2,R(27)/2,0)]
    while st:
        y,d,depth=st.pop()
        lo=lower(x,y,dx,d)
        if lo is not None and lo>0:
            leaves+=1
            continue
        assert depth<21,(x,y,d,lo)
        st.extend([(y+w*d/2,d/2,depth+1) for w in (-1,1)])

def band(hmax):
    global leaves, upper
    dx=R(9)/4
    st=[(-R(15)/4,R(27)/2,dx,R(27)/2,0)]
    while st:
        x,y,u,v,lvl=st.pop()
        bound=lower(x,y,u,v)
        if bound is not None and bound>R(1)/2:
            leaves+=1
            continue
        if bound is not None and u<=hmax and v<=hmax:
            upper+=8*u*v*(1-2*bound)
            leaves+=1
            continue
        assert lvl<40
        if u>v:
            st.extend([(x+e*u/2,y,u/2,v,lvl+1) for e in (-1,1)])
        else:
            st.extend([(x,y+e*v/2,u,v/2,lvl+1) for e in (-1,1)])

if __name__=='__main__':
    start=perf_counter()
    enclosures()
    a,eps=solve()
    trunc=22*eps
    assert trunc<R(2)/10000000
    far=2*sum(abs(a[n])*hu(n,R(24)) for n in a)+trunc
    print('exterior amplitude upper',far)
    assert far<R(962)/1000
    leaves=0
    upper=R(0)
    # Test actual backflow away from the disks.
    j,_,_,_,e=data(-R(18)/5,R(0),R(0))
    assert j+e<-R(68)/100
    print('negative flux',j,'error <=',e)
    lines=[-240,-210,-180,-150,-120,-90,-60,-15,15,45,55,85,115,145,175,205,235,240]
    assert [(x,y) for x,y in zip(lines,lines[1:]) if y-x>30]==[(-60,-15)]
    for x in lines[1:-1]:
        line(x)
    print("vertical slabs passed, leaves",leaves, "seconds",perf_counter()-start)
    band(R(1)/16)
    print("allowed area bound",upper,"leaves",leaves,"seconds",perf_counter()-start)
    # Certify j_01 > 12/5 by alternating series positivity of J1 on (0,12/5].
    assert (R(12)/5).bessel_j(0)>0
    assert upper<R(3171)/100<2*R.pi()*(R(12)/5)**2
    assert R.pi()>3 and R.pi()<2*R.pi()*(R(12)/5)**2
    print('PI520 validated exclusion PASS')
