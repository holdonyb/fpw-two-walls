"""PI522. Independent logarithmic product integration on analytic walls.
The side experiment used interior sources. This calculation uses none.
Finite samples do not bound a continuum or identify all exceptional k.
"""
import os
for key in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS',
            'BLIS_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
from scipy.special import hankel1, j0
pi=np.pi
if not __debug__:
    raise RuntimeError("assertions required")

def solve(N,k,alpha,phase,a,waves):
    assert N%2==1
    th=phase+np.arange(N)*2*pi/N
    z=np.exp(1j*th)
    x=a*z+sum(b*z**(-n) for n,b in waves.items())
    xp=1j*a*z-sum(1j*n*b*z**(-n) for n,b in waves.items())
    assert a>sum(n*abs(b) for n,b in waves.items())
    h=abs(xp)
    u=np.exp(-1j*alpha)
    dX=(xp*u).real
    # The log-circular convolution has symbol 1/(2|n|) at n!=0.
    m=np.rint(np.fft.fftfreq(N)*N).astype(int)
    symbol=np.zeros(N)
    symbol[1:]=.5/np.abs(m[1:])
    ii=(np.arange(N)[:,None]-np.arange(N))%N
    weights=np.fft.ifft(symbol).real[ii]
    dist=abs(x[:,None]-x)
    chord=abs(z[:,None]-z)
    np.fill_diagonal(chord,1)
    np.fill_diagonal(dist,1)
    bessel=j0(k*dist)
    np.fill_diagonal(bessel,1)
    smooth=.25j*hankel1(0,k*dist)+np.log(chord)/(2*pi)*bessel
    smooth[np.diag_indices(N)]=(np.log(2/(k*h))-np.euler_gamma+.5j*pi)/(2*pi)
    S=weights*bessel+(2*pi/N)*smooth
    Q=np.linalg.solve(S,np.exp(1j*k*(x*u).real))
    diff=lambda f:np.fft.ifft(1j*m*np.fft.fft(f))
    Qp=diff(Q)
    # Raw near-wall coefficient using physical q=Q/h and ds=h dtheta.
    v=(np.conj(Q)*Qp).imag
    direct=dX/h**2*((Q/h).conj()*diff(Q/h)).imag
    assert np.max(abs(direct-dX*v/h**4))<1.e-7
    L=np.log(2/(k*a))-np.euler_gamma+.5j*pi
    low=1/L+2j*k*a*np.cos(th-alpha)
    e=max(np.max(abs(Q-low)),np.max(abs(Qp+2j*k*a*np.sin(th-alpha))))
    ratio=e/(k*k*(1+abs(np.log(k))))
    lead=-2*k*a*(1/L).real*np.sin(th-alpha)
    lap=weights+(2*pi/N)*(-np.log(dist/chord)/(2*pi))
    lap[np.diag_indices(N)]-=np.log(h)/N
    assert np.max(abs(lap@np.ones(N)+np.log(a)))<1e-10
    assert np.max(abs(lap@(2*a*np.cos(th-alpha))-(x*u).real))<1e-10
    return np.array([direct[0],(dX*lead/h**4)[0],ratio,v[0],lead[0],dX[0]])

def main():
    shape={1:1j/3}
    theta=np.arctan(1/3)
    for k in (.0002,.001,.01,.06,.1,.5,2.,8.):
        for alpha in (0.,.71):
            def test(N):
                return solve(N,k,alpha,alpha+theta/2,1,
                    {n:b*np.exp(1j*(n+1)*alpha) for n,b in shape.items()})
            r=test(117)
            b=test(185)
            assert abs(r[0]-b[0])<2e-10 and r[0]<0 and r[-1]>0
            if alpha==0:
                base=r
                print(f'k={k:.5g} coefficient={r[0]:+.11g} leading={r[1]:+.11g} scaled_C1={r[2]:.6f}')
            else:
                assert abs(r[0]-base[0])<1.e-10
        if k==.01: assert -.000127<r[0]<-.000126
    for phase in (theta-0.03,theta,theta+0.03):
        r=solve(151,.001,0.,phase,1,shape)
        assert r[3]<0 and abs(r[3]/r[4]-1)<.01
        if phase==theta: assert abs(r[5])<1e-12
        else: assert r[0]*(phase-theta)>0
    # Circle and aligned elliptic support are exceptional; do not assert
    # a nonzero leading factor or infer a universal sign in these cases.
    for shape in ({},{1:1/3}):
        r=solve(137,.03,0.,0.,1.,shape)
        assert abs(r[3])<2.e-11 and abs(r[5])<1.e-13
    # A nonsymmetric wall with several Laurent terms, scaling at fixed k*d.
    waves={1:.11+.13j,2:-.044+.06j,3:.02j}
    lam=1.7
    for k in [.003,.017,.18]:
        a=solve(171,k,.3,.37,1.,waves)
        b=solve(171,k/lam,.3,.37,lam,{j:lam*c for j,c in waves.items()})
        assert abs(a[0]-lam**3*b[0])<2.e-11
        assert a[2]<2 and abs(a[0]-a[1])<.5*abs(a[1])
    print('PI522 PASS. Product-integration diagnostics only.')
if __name__=='__main__':
    main()
