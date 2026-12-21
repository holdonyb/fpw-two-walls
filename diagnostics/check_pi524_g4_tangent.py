"""PI524. A verified support-line test on the entire complement of a rectangle.
Only real or complex balls and integers are used in comparisons.
"""
from functools import lru_cache
from time import perf_counter
from flint import arb,acb,ctx

if not __debug__:
    raise RuntimeError('run without -O')
ctx.threads=1
ctx.prec=136
R,Z,I=arb,acb,acb(0,1)
a=R(145)/100
y0=R(234)/100
xm,xp=R(34)/10,R(895)/100
L=12
N=20
ts=[R(5)/2,R(2),R(3)]
def H(n,r):
    return acb(r.bessel_j(n),r.bessel_y(n))

def radial(r):
    h=[H(0,r),H(1,r)]
    for j in range(1,N+3):
        h.append((2*j/r)*h[j]-h[j-1])
    return h

# For n>=20, w_n/w_{n+1} <= .62/n^2. Use a shared upper
# bound for the order tails and for the shifted Hankel tails (0<=j<=3).
def init():
    assert R(1)-a*a/4>0 and a.bessel_y(1)<0 and a.bessel_y(2)<a.bessel_y(1)/a
    assert a.bessel_y(3)<2*a.bessel_y(2)/a and a*a<6
    assert 1-a*a/(2*N*(N-1))>0
    d=[a.bessel_y(i)/a.bessel_j(i) for i in range(N+1)]
    assert -d[N]>20*max(ts)
    assert a*a/4*R(21)/20/(1-a*a/(2*N*(N-1)))/(1-a*a/(4*(N+1))) < R(62)/100
    assert R(62)/100*(R(1)/N+2*(1+R(3)/N)/y0)**2 < R(7)/10
    assert R(62)/100/N**2<R(1)/500
    assert (R.pi()/(2*y0))**2+(3*R.pi()/(xm+xp))**2>1
    assert (R.pi()/y0)**2+(R.pi()/(xm+xp))**2>1
    assert 2*y0<xm+xp and a<y0 and y0<xm and xm<xp and xp<L
    assert ts[1]==2 and all(t>=2 for t in ts)
    out=[]
    for t in ts:
        assert min(t-x for x in d)>0
        inv=tuple(1/(t-x) for x in d)
        J=tuple((1 if j==0 else 2)*inv[j] for j in range(N+1))
        B=sum(J)+J[-1]/499
        C=((1+t*t)*B).sqrt()/2
        A=tuple(-((t+I)/2)*I**n*J[n] for n in range(N+1))
        out.append((C,J,A))
    return out

def sums(J,h,l):
    return sum(J[n]*abs(h[n+l])**2 for n in range(N+1))
def tsqr(J,h,l):
    return J[N]*abs(h[N+l])**2*7/3

# Monotone radial bounds at a lower radius valid on a complete rectangle.
@lru_cache(None)
def bounds(j):
    lo=R(j)/100
    h=radial(lo)
    return tuple(tuple((sums(J,h,l)+tsqr(J,h,l)).sqrt().upper()
                       for l in range(4)) for C,J,A in cfg)

def base():
    for j in range(234,1201,150):
        h=radial(R(j)/100)
        assert all(q<abs(h[i+1]) for i,q in enumerate(map(abs,h[:-1])))
    C,J,A=cfg[0]
    far=2*C*bounds(1200)[0][0]
    assert far<R(926)/1000
    Cmax=max(cc[0].upper() for cc in cfg)
    h=radial(y0)
    bb=cfg[1][1]  # t = 2
    tails=[2*Cmax*tsqr(bb,h,l).sqrt() for l in range(2)]
    print('far amplitude <',far.str(9),'true omitted jets <=',*[x.str(7) for x in tails])
    return tails

def check(x,y,dx,dy,ty,lo):
    r=(x*x+y*y).sqrt()
    h=radial(r)
    unit=acb(x,y)/r
    e={0:Z(1)}
    for i in range(1,N+1):
        e[i]=e[i-1]*unit
        e[-i]=e[i].conjugate()
    # combine the positive and negative n columns with the exact
    # Jacobi-Anger signs before taking each spatial derivative.
    trig=[e[i].real for i in range(N+1)]
    si=[e[i].imag for i in range(N+1)]
    hp=[-h[1]]+[(h[i-1]-h[i+1])/2 for i in range(1,N+1)]
    r2=r*r
    n2=[R(i*i)/r2 for i in range(N+1)]
    hpp=[(n2[i]-1)*h[i]-hp[i]/r for i in range(N+1)]
    V=[h[i]*trig[i] for i in range(N+1)]
    Vr=[hp[i]*trig[i] for i in range(N+1)]
    Vt=[-h[i]*si[i]*i/r for i in range(N+1)]
    Vrr=[hpp[i]*trig[i] for i in range(N+1)]
    Vrt=[-(hp[i]-h[i]/r)*si[i]*i/r for i in range(N+1)]
    Vtt=[(hp[i]/r-n2[i]*h[i])*trig[i] for i in range(N+1)]
    H2=[abs(v)**2 for v in h]
    H2p=[hp[i]*h[i].conjugate() for i in range(N+1)]
    HH=[abs(v)**2 for v in hp]
    T=[n2[i]*H2[i] for i in range(N+1)]
    H2pp=[hpp[i]*h[i].conjugate()+HH[i] for i in range(N+1)]
    HHp=[2*(hpp[i]*hp[i].conjugate()).real for i in range(N+1)]
    Tp=[2*n2[i]*(H2p[i].real-H2[i]/r) for i in range(N+1)]
    ca,sa=unit.real,unit.imag
    ar,at=(sa,ca) if ty else (ca,-sa)
    delta2=dx*dx+dy*dy
    p=(I*x).exp()
    # The incident plane wave is exp(i*x). ty=1 is a vertical tangent.
    for hidx,(c,B,A) in enumerate(cfg):
        def center(v):
            return sum(X*Y for X,Y in zip(A,v))
        def wt(v):
            return sum(X*Y for X,Y in zip(B,v))
        Q=p+center(V)
        qr=I*ca*p+center(Vr)
        qt=-I*sa*p+center(Vt)
        qe=ar*qr+at*qt
        g00=wt(H2)
        g10=ar*wt(H2p)
        radial_sq=wt(HH)
        tang_sq=wt(T)
        g11=ar**2*radial_sq+at**2*tang_sq
        # b=[Q,qe]^* adj(G), giving a real-linear separating test.
        b0=Q.conjugate()*g11-qe.conjugate()*g10
        b1=qe.conjugate()*g00-Q.conjugate()*g10.conjugate()
        s0,s1=abs(b0),abs(b1)
        cross=2*b1*b0.conjugate()
        s=(s0*s0*g00+s1*s1*g11+(cross*g10).real).sqrt()
        margin=(b0*Q+b1*qe).real-c*s-s0*tails[0]-s1*tails[1]
        if not (s>0 and margin>0):continue
        _,l1,l2,l3=bounds(lo)[hidx]
        cost=delta2/2*(s0*(1+2*c*l2)+s1*(1+2*c*l3)+c*(s0*l1+s1*l2)**2/s)
        if not margin>cost:continue
        # Gradient of the center minus support function with b held fixed.
        qrr=-(ca**2)*p+center(Vrr)
        qrt=ca*sa*p+center(Vrt)
        qtt=-(sa**2)*p+center(Vtt)
        g_r=(2*s0**2*wt(H2p).real+(cross*ar*wt(H2pp)).real+
            s1*s1*(ar**2*wt(HHp)+at**2*wt(Tp)))
        g_t=((cross*at*wt(H2p)).real+2*s1*s1*ar*at*(radial_sq-tang_sq))/r
        dr=(b0*qr+b1*(ar*qrr+at*qrt)).real-c*g_r/(2*s)
        dt=(b0*qt+b1*(ar*qrt+at*qtt)).real-c*g_t/(2*s)
        penalty=dx*abs(ca*dr-sa*dt)+dy*abs(sa*dr+ca*dt)
        if margin>cost+penalty+R(1)/1000000:
            return True
    return False

def certify(side,x0,x1,y,z,ty):
    st=[((x0+x1)/2,(y+z)/2,(x1-x0)/2,(z-y)/2,0)]
    leaves=0
    tries=0
    while st:
        x,y,dx,dy,level=st.pop()
        # Exact lower endpoint of guaranteed radial enclosure (centi-units).
        low=(abs(x)-dx).lower() if (abs(x)-dx).lower()>0 else R(0)
        sy=(y-dy).lower() if (y-dy).lower()>0 else R(0)
        r2=low**2+sy**2
        if r2>144:
            leaves+=1
            continue
        if dx<R(1)/4 and dy<R(1)/4:
            tries+=1
            # lo=234 is admitted from the side's defining coordinate.
            lo=max(234,min(1200,int(float(r2.sqrt())*100)-1))
            assert lo==234 or r2> (R(lo)/100)**2
            if check(x,y,dx,dy,ty,lo):
                leaves+=1
                continue
        assert level<32, (x,y,dx,dy,side)
        if dx>dy:
            st.extend((x+r*dx/2,y,dx/2,dy,level+1) for r in (-1,1))
        else:
            st.extend((x,y+r*dy/2,dx,dy/2,level+1) for r in (-1,1))
    print(side, 'boxes',leaves,'tests',tries,'s',round(perf_counter()-start,2),flush=True)
if __name__=='__main__':
    start=perf_counter()
    cfg=init()
    tails=base()
    certify('right',xp,R(12),R(0),R(12),True)
    certify('left',R(-12),-xm,R(0),R(12),True)
    certify('top',R(-12),R(12),y0,R(12),False)
    print('PI524 PASS. Every support-line obstacle is contained in the rectangle.')
