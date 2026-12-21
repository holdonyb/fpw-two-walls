"""Stress the scale R=N^(3/2), M=N^(1/12) and selected identical disks.
The proof of rates and the exact disk equations are separate from this script.
"""
import numpy as np
from scipy.special import jv, hankel1
from scipy.sparse.linalg import LinearOperator, gmres

def sparse(n):
    R=n**1.5
    beta=n**(-.25)
    M=n**(1/12)
    rho=np.exp(-np.pi*n**(1/6)/6)
    t=2*np.pi*np.arange(n)/n
    y=np.exp(1j*t)
    e=np.exp(1j*R*y.real)
    h=2+(y/e).real
    col=np.zeros(n, complex)
    col[1:]=hankel1(0, 2*R*np.sin(t[1:]/2))
    eig=np.fft.fft(col)
    norm=abs(eig).max()
    assert min(2*R*np.sin(t[1:]/2))>5*n**.5
    assert norm < 5
    v=np.array([0j,1.2+1j,2j,-4.+2.3j,6.+8.j])
    phi=(np.exp(-1j*np.outer(y.real,v.real)-1j*np.outer(y.imag,v.imag)))
    target=jv(1,abs(v))*np.exp(1j*np.angle(v))
    focus=np.max(abs(1j*y@phi/n-target))
    A1=abs(e@phi/n).max()
    A2=abs((e**2/y)@phi/n).max()
    assert focus<2e-10 and (A1+A2)/beta<4
    sample=np.random.default_rng(n)
    mask=(sample.random(n)<h/3)
    assert .55<mask.mean()<.75
    operator=lambda b:mask*np.fft.ifft(eig*np.fft.fft(mask*b))
    test=sample.normal(size=n)+1j*sample.normal(size=n)
    assert np.linalg.norm(operator(test))<norm*np.linalg.norm(test)
    discrepancy=abs(((3*mask-h)*e)@phi/n).max()
    assert discrepancy*np.sqrt(n)<7
    D=hankel1(0,rho)/jv(0,rho)
    assert abs(D+1j/(3*M*beta))<2
    # finite monopole projection only
    op=LinearOperator((n,n),matvec=lambda v:v+operator(v)/D,dtype=complex)
    b,info=gmres(op,-mask.astype(float)*e/D,rtol=2.e-12,atol=0,restart=40,maxiter=10)
    assert info==0 and np.linalg.norm(D*b+operator(b)+mask*e)<1.e-8
    relative=abs((b@phi)*(-2/M)/np.sqrt(R)-target).max()
    print('N',n,'||A||',round(norm,5),'beta||A||',round(norm*beta,5),
          'fraction', round(mask.mean(),4),'rounded error',round(discrepancy,6),
          'rapid modes',round(A1+A2,5),'monopole error',round(relative,5))
    return norm*beta
if __name__=='__main__':
    beta_norm=[sparse(n) for n in (1024,4096,16384,65536,131072)]
    assert beta_norm[-1]<.045 and beta_norm[0]>2*beta_norm[-1]
    print('PASS sparse scale diagnostic, no endpoint inferred')
