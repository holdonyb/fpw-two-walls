"""Independent signed-order test of PI524 center, derivatives and Gram row.
Compares Cartesian raising/lowering to polar formulas without reading the
interval verifier. Floating diagnostics only. Exercise a failed smaller box too.
"""
import os
for key in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS',
            'BLIS_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
from scipy.special import jv,yv,hankel1,h1vp

if not __debug__:
    raise RuntimeError("assertions required")
def probe(x,y,t,ty):
    # Cartesian signed orders and both tangent orientations.
    N=20
    v=np.arange(-N,N+1)
    r=np.hypot(x,y)
    ca=x/r
    sa=y/r
    h=lambda a:hankel1(a,r)*(ca+1j*sa)**a
    c=-.5*(t+1j)*(1j**v)
    w=t-yv(v,1.45)/jv(v,1.45)
    p=np.exp(1j*x)
    b,bm,bp,bmm,bpp=[h(v+j) for j in (0,-1,1,-2,2)]
    X=(bm-bp)/2
    Y=1j*(bm+bp)/2
    XX=(bmm-2*b+bpp)/4
    XY=1j*(bmm-bpp)/4
    YY=-(bmm+2*b+bpp)/4
    M=np.array([[b,Y if ty else X],[X,XY if ty else XX],[Y,YY if ty else XY]])
    P=np.array([[p,0 if ty else 1j*p],[1j*p,0 if ty else -p],[0,0]])
    jets=P+M@(c/w)
    G=lambda m,n:(m/w)@n.conj().T
    gram=[G(M[0],M[0])]+[G(b,M[0])+G(M[0],b) for b in M[1:]]
    n=np.arange(N+1)
    H=hankel1(n,r)
    Hp=h1vp(n,r)
    Hpp=h1vp(n,r,2)
    wt=(1+(n>0).astype(int))/w[N:]
    th=np.arctan2(y,x)
    cs,sn=np.cos(n*th),np.sin(n*th)
    ctr=lambda u:np.dot(c[N:]*wt,u)
    cr=(1j*ca*p+ctr(Hp*cs))
    ct=(-1j*sa*p-ctr(H*n*sn/r))
    crr=-ca**2*p+ctr(Hpp*cs)
    crt=ca*sa*p-ctr((Hp-H/r)*n*sn/r)
    ctt=-sa*sa*p+ctr((Hp/r-H*n*n/r**2)*cs)
    f,g=(sa,ca) if ty else (ca,-sa)
    rj=np.array([cr,f*crr+g*crt])
    tj=np.array([ct,f*crt+g*ctt])
    cross=np.array([[p+ctr(H*cs),f*cr+g*ct],ca*rj-sa*tj,sa*rj+ca*tj])
    assert np.allclose(cross,jets,rtol=1e-11,atol=3e-13)
    def mat(a,h,d):
        return np.array([[a,h.conjugate()],[h,d]])
    dot=lambda a:np.dot(wt,a)
    m,h0,r2,t2=[dot(a) for a in (abs(H)**2,Hp*H.conj(),abs(Hp)**2,abs(H*n/r)**2)]
    h1=dot(Hpp*H.conj()+abs(Hp)**2)
    Mr=mat(2*h0.real,f*h1,2*f*f*dot((Hpp*Hp.conj()).real)+2*g*g*dot(
                    n*n/r**2*((Hp*H.conj()).real-abs(H)**2/r)))
    Mt=mat(0,g*h0,2*f*g*(r2-t2))/r
    alt=[mat(m,f*h0,f*f*r2+g*g*t2),ca*Mr-sa*Mt,sa*Mr+ca*Mt]
    err=np.max(abs(np.array(alt)-np.array(gram)))
    assert err<1e-10
    G0=gram[0]
    # Factor as a norm to avoid subtractive cancellation in the quadratic form.
    t0=np.linalg.solve(np.linalg.cholesky(G0),jets[0])
    sol=float(np.vdot(t0,t0).real)
    assert np.linalg.norm(G0@np.linalg.solve(G0,jets[0])-jets[0])<1.e-9
    return err,sol-sum(1/w)*(1+t*t)/4
if __name__=='__main__':
    rng=np.random.default_rng(524)
    dev=0.
    for j in range(66):
        r=rng.uniform(2.34,12)
        th=rng.uniform(-np.pi,np.pi)
        for t in (2.,2.5,3.):
            for ty in (False,True):
                err,sign=probe(r*np.cos(th),r*np.sin(th),t,ty)
                dev=max(dev,err)
                if ((ty and not -3.4<=r*np.cos(th)<=8.95) or
                      (not ty and abs(r*np.sin(th))>2.34)) and t==2.5:
                    assert max(probe(r*np.cos(th),r*np.sin(th),a,ty)[1] for a in (2,2.5,3))>0
    # A more aggressive forward support cap at 7.8 is not certified at x=8.
    assert max(probe(8.,0.,a,True)[1] for a in (2,2.5,3))<0
    print('396 signed-order jet checks, max Gram discrepancy',dev)
    print('PI524 independent diagnostic PASS')
