"""PI526. Supplementary diagnostics. No file imports or proof by sampling."""
import numpy as np
from scipy.special import hankel1, j1, jv, jn_zeros, jvp
from scipy.optimize import brentq

pi = np.pi
a, b = jn_zeros(1,2)
E = np.exp
C = a*jvp(1,a)/jvp(1,b)
def R(j):
    return hankel1(j,b)/hankel1(j,a)

def shape():
    assert 1-3/(4*a*a) < (pi/(b-a))**2
    assert 4*(pi/(b-a))**2-1/(4*a*a) > 1
    def det(k,n):
        return (hankel1(n,k*a).conjugate()*hankel1(n,k*b)).imag
    ratios = []
    for n in range(4):
        val = brentq(lambda x:det(x,n), .9, 1.25)
        ratios.append(val*val)
    print("annular first radial eigenvalues, orders 0..3",ratios)
    assert ratios[0]<1 and ratios[2]>1 and abs(ratios[1]-1)<1e-12
    j3=jv(3,b)-R(3)*jv(3,a)
    assert abs(j3)>1e-2
    hs=[]
    for theta in np.linspace(.1, 2*pi, 19):
        z=E(1j*theta)
        mat=np.array([[-C*R(3), b],[-C*R(1).conjugate(),b]])
        h,l=np.linalg.solve(mat, [1j*z*j3/jvp(1,b),0.])
        assert abs(l-R(1).real**2*h)<1e-13
        hs.append(abs(h))
        for radius,g in ((a,h),(b,l)):
            # independent quadrature of traces against the two fixed modes
            t=2*pi*(np.arange(513)+.123)/513
            ct=np.exp(1j*t)
            # include tangential as well as normal motion
            dg=2*(g*ct**2).real + .7j*np.sin(4*t) + .53*np.cos(7*t)
            def trace(eps):
                y=radius*ct*(1+eps*dg)
                f=j1(abs(y))*y/abs(y)
                return np.array([f,np.conj(f)])@np.vstack([ct,ct.conjugate()]).T/len(t)
            eps=5.e-6
            jet=(trace(eps)-trace(-eps))/(2*eps*radius*jvp(1,radius))
            assert abs(np.linalg.det(jet)-abs(g)**2)<8e-9
            assert np.linalg.svd(jet,compute_uv=False).min()>.01
    print("min/max shape split abs(h2)",min(hs),max(hs))

def reciprocal():
    # Synthetic single layer with complex coefficients.
    # Tests incoming-outgoing conversion with no physical-shape assumption.
    t=2*pi*(np.arange(777)+.321)/777
    y=np.exp(1j*t)*(1.25+.23*np.cos(3*t))
    q=(.2+.5j)*np.exp(-.4j*np.sin(5*t))+.9*np.exp(1j*t)
    dirs=E(1j*2*pi*(np.arange(321)+.145)/321)
    density=.5j*E(-1j*(dirs[:,None].conjugate()*y[None,:]).real)@q.conj()/len(t)
    def G(x):return .25j*hankel1(0,abs(x-y))
    err=0.
    for x in (1.6+.3j, 7j, -13., 23.-19j,0.2):
        uh=(E(1j*np.real(x))-np.mean(G(x)*q)).conjugate()
        alt=E(-1j*np.real(x))+np.mean(E(1j*(dirs.conjugate()*x).real)*density)-np.mean(G(x)*q.conj())
        err=max(err,abs(uh-alt))
    print("time reversal residual",err)
    assert err<4e-13 and np.linalg.norm(density)>.1
    # Noncoincident +/- atoms survive multiplication as long as density!=0.
    f1=np.r_[1.,0.,np.zeros_like(density)]
    f2=np.r_[0.,1.,density]
    multip=np.r_[1.,-1.,dirs]
    F=np.array([f1,f2,multip*f1,multip*f2])
    assert np.linalg.matrix_rank(F,tol=1e-9)==3

if __name__=='__main__':
    shape()
    reciprocal()
    print('PASS finite stress only')
