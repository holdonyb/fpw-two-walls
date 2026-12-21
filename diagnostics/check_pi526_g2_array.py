"""PI526. Direct passive synthesis, equal-radius rounding and unit replication.
No import of the project tests. Finite sanity checks, not an interval certificate.
"""
import numpy as np
from scipy.special import hankel1,jv
from scipy.linalg import solve
pi=np.pi
gamma=np.sqrt(2/pi)*np.exp(-1j*pi/4)

def screen(N):
    R=N/5
    phase=np.exp(1j*R)
    i=np.arange(N)
    t=2*pi*i/N
    u=np.exp(1j*t)
    src=np.exp(1j*R*u.real)
    x=np.array([0j,.15+.6j,-.26+1.4j,2.31-2.1j])
    z=u.conj()[:,None]
    mat=np.exp(-1j*(z*x).real)
    # Direct |inc|=1 calibration. l1 safe bound on the selected trigonometric polynomial.
    m=9
    D=np.sum(np.exp(1j*(t[:, None]-pi)*np.arange(-m,m+1)),axis=1)
    A=1j*u-D
    M=2.01*(2*m+2)/abs(gamma)
    coeff=1j/(gamma*phase)
    h=2+(2/M)*(coeff*A*src.conj()).real
    assert min(h)>1 and max(h)<3
    assert max(abs(M*h*src-(2*M*src+coeff*A+(coeff*A).conj()*src**2)))<3e-12
    intended=np.exp(1j*x.real)+A@mat/N
    v0=jv(1,abs(x))*np.exp(1j*np.angle(x))
    assert max(abs(intended-v0))<1.e-4
    first=np.exp(1j*x.real)-1j*M*gamma*phase*((h*src)@mat/N)
    directed=max(abs(first-intended))
    # Exact uniform-radius selection in a *finite* field test space plus counts.
    hp=2+np.cos(t-R*np.cos(t))
    vectors=np.column_stack([mat*src[:,None],np.ones(N)])
    S=np.zeros(vectors.shape[1],dtype=complex)
    S2=0.
    count=0
    subset=np.zeros(N,bool)
    for i in range(N):
        v=vectors[i]
        c=hp[i]
        mid=np.vdot(S,v).real + (.5*(3-2*c))*np.vdot(v,v).real
        take=mid < 0
        count+=int(take)
        subset[i]=take
        S+=(3*take-c)*v
        S2+=c*(3-c)*np.vdot(v,v).real
    assert np.vdot(S,S).real<=S2+1e-8
    assert np.linalg.norm((3*subset-hp)@vectors-S)<1e-8
    assert .51<count/N<.82
    diff=np.linalg.norm(S)/N
    print('grid',N,'calibrated leading average error',directed,
          'selected',count,'share',count/N,'discrepancy',diff)
    return directed

def replicate(n,D):
    # Exact finite-dimensional multiple scattering for q centers in one
    # monopole model as a stress test of translation, diagonal and forcing.
    y=1j*np.arange(n)*D
    m=abs(y[:,None]-y[None,:])
    z=np.exp(1j*y.real)
    assert np.all(z==1)
    s=(.3+.2j)
    m[np.diag_indices(n)]=1
    coupling=s*hankel1(0,m)
    coupling[np.diag_indices(n)]=0
    alpha=max(np.sum(abs(coupling),axis=1))
    assert alpha<=2*np.sqrt(n/D)
    field=solve(np.eye(n)-coupling,z)
    assert max(abs(field-z))<=alpha/(1-alpha)+1e-12
    assert max(abs(field-z-coupling@field))<3e-13
    return alpha

if __name__=='__main__':
    a=screen(4096)
    b=screen(65536)
    assert b<a and b<2.
    print('q=1,2,4,16,64,256 with D=100q',
          [round(replicate(q,100*q),5) for q in [1,2,4,16,64,256]])
    print('PASS finite independent diagnostics only')
