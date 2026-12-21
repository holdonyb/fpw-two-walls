"""PI523. Check the four multi-center constants and the coercivity signs.
Every acceptance comparison is a ball inequality or an integer check.
"""
from flint import arb, acb, ctx
import math

if not __debug__:
    raise RuntimeError("run without -O")
ctx.prec=256
ctx.threads=1
R=arb
I=acb(0,1)
def h(x,n):
    return acb(x.bessel_j(n), x.bessel_y(n))
def J(x,n):
    return x.bessel_j(n)
def zsign():
    r=R(383)/100
    # J2(x)=(x^2/8)*g(x^2/4). Cubic lower polynomial decreases.
    u=r*r/4
    assert 1-u/3+u**2/24-u**3/360>0
    assert J(r,1)>0
    assert 2/R.pi()<1
    for i, bound in [(1,799),(2,804)]:
        assert R(12).sqrt()*abs(h(R(12),i))<R(bound)/1000
    for x in [R(1)/4,R(92)/100,R(145)/100,R(35)/10]:
        # One harmonic, choose arbitrary regular incident and outgoing
        # coefficients. Check the bilinear sign also when Q need not be positive.
        for n in (0,1,2,5,11):
            p=acb(-3,5)/7
            b=acb(2,-3)/8
            g=p*J(x,n)+b*h(x,n)
            gp=(p*(J(x,n-1)-J(x,n+1))+b*(h(x,n-1)-h(x,n+1)))/2
            vp=g*(J(x,n-1)-J(x,n+1))/(2*J(x,n))
            A=2*R.pi()*x*g.conjugate()*(gp-vp)
            B=4*(x.bessel_y(n)/J(x,n)*abs(b)**2-(b*p.conjugate()).imag)
            C=4*(abs(b)**2+(b*p.conjugate()).real)
            assert abs(A-acb(B,C))<R(1)/10**25
            assert abs(A-acb(B,-C))>R(1)/10
    # The m=0 isotropic term changes sign at the largest a.
    assert R('0.92').bessel_y(0)>0
    assert R('0.8').bessel_y(0)<0

def test(a,eps,d_bound,target):
    radius=R('3.83')
    t=R(3)/2
    g=(1+t*t).sqrt()
    vals=[R(0) for _ in range(4)]
    D=lambda i:a.bessel_y(i)/J(a,i)
    assert 0<a<1 and t>D(0) and D(1)<0 and -a.bessel_y(2)>-a.bessel_y(1)/a
    assert -D(10)>19*t
    for n in range(11):
        w=t-D(n)
        assert w>0
        H=abs(h(radius,n))
        last=[(1 if n==0 else 2)*q/w for q in [R(1),H,H*H,math.factorial(n)**2]]
        vals=[x+y for x,y in zip(vals,last)]
    q=2*a*a*(2/radius+R(1)/10)**2
    # Use the common conservative ratio on the first three sums.
    assert q<R('0.656')
    qd=R(22)/19*a*a
    assert qd<1
    totals=[x+y*r/(1-r) for x,y,r in zip(vals,last,[q,q,q,qd])]
    B0,B1,B2,D2=totals
    assert D2<d_bound
    assert 1-2*g*D2*eps>0 and eps**(-2)>=24
    if a>R('.9'):
        for s,r in zip(totals,['1.34178','.55171','.226951']):
            assert s<R(r)
        assert g*(B1+(B0*B2).sqrt())/2<R('.99473')
    val=g*B0.sqrt()*(B2.sqrt()+(2*D2).sqrt()*eps)
    upper=val/(1-2*g*D2*eps)
    assert upper<target<1
    print('a, eps, D upper, original upper, enlarged-denominator-cost upper',
        *[x.upper().str(11) for x in (a,eps,D2,val/(1-g*D2*eps),upper)])
if __name__=='__main__':
    zsign()
    for args in [('.25','.20','.498','.963'),('.65','.04','1.082','.972'),
                 ('.8','.015','1.439','.992'),('.92','.0004','1.842','.9991')]:
        test(*map(R,args))
    print('PI523 PASS. The analytic comparison controls uncomputed orders.')
