"""PI520 independent stress checks. Finite sampled data, never an enclosure."""
import math
import os
for key in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS',
            'BLIS_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[key]='1'

import numpy as np
from scipy.special import hankel1, jn_zeros
from scipy.optimize import linprog

centers = (-2.2j, 2.2j)

def basis(z, n):
    r = np.abs(z)
    u = z/r
    return hankel1(abs(n), r)/hankel1(abs(n), 1.) * u**n

def solve(p):
    # Fit the boundary on a redundant, phase-shifted grid on both circles.
    theta = (np.arange(6*p+5)+.143)*2*np.pi/(6*p+5)
    z = np.hstack([c + np.exp(1j*theta) for c in centers])
    A = np.column_stack([basis(z-c,n) for c in centers for n in range(-p,p+1)])
    coeff, _, rank, sv = np.linalg.lstsq(A, -np.exp(1j*z.real), rcond=None)
    assert rank==2*(2*p+1) and sv[0]/sv[-1]<100
    return coeff.reshape(2,-1)

def field(z, a):
    p = (a.shape[1]-1)//2
    v = np.exp(1j*z.real)
    vx = 1j*v
    norm = hankel1(np.arange(p+1),1.)
    for c,coef in zip(centers,a):
        r = abs(z-c)
        u = (z-c)/r
        h0 = hankel1(0,r)
        h1 = hankel1(1,r)
        v += coef[p]/norm[0]*h0
        vx -= coef[p]/norm[0]*h1*u.real
        u_n = np.ones_like(u)
        for n in range(1,p+1):
            u_n *= u
            hp, hm = u_n*coef[p+n], u_n.conj()*coef[p-n]
            v += (hp+hm)*h1/norm[n]
            vx += ((hp+hm)*(h0 - (n/r)*h1)*u.real
                   -1j*(hp-hm)*h1*(n/r)*u.imag)/norm[n]
            h0,h1 = h1,(2*n/r)*h1-h0
    return v,vx

def boundary_and_derivative(a):
    z = np.hstack([c+np.exp(2j*np.pi*np.arange(1009)/1009) for c in centers])
    residual = np.max(abs(field(z,a)[0]))
    z = np.array([3+.6j, -1.02+2.3j, -4+3j, .7+.2j, 0-1.02j])
    h = 1.1e-5
    p = (a.shape[1]-1)//2
    def direct(z):
        return np.exp(1j*z.real)+sum(row[p+n]*basis(z-c,n)
            for c,row in zip(centers,a) for n in range(-p,p+1))
    err = max(abs(field(z,a)[1]-(direct(z+h)-direct(z-h))/(2*h)))
    assert err < 2e-8 and residual<2e-9
    return residual,err

def dual(vals):
    """Unit grid length. v_infty=1. lambda>1, allowing either limiting endpoint."""
    x = np.sort(vals[vals<1])
    if not x.size:
        return 0.,0.
    s = np.cumsum(x)
    roots = np.flatnonzero((s>=0) & (x>0))
    if not len(roots):
        return len(x)-s[-1],1.
    i = roots[0]
    return i-(s[i-1] if i else 0.)/x[i], 1/x[i]

def check_dual():
    # Independent LP in lambda and one slack per cell, including the cutoff case.
    rng = np.random.default_rng(123125)
    for x in [np.array([-4.,.6,.7,1.1]),np.array([0.,0.,1.]),
              np.array([-1.,.25,.75,2.]),np.array([2.,1.])]+[
                  rng.uniform(-.7,1.7,17) for _ in range(50)]:
        opt = linprog(np.r_[0.,np.ones(len(x))],A_ub=-np.c_[x,np.eye(len(x))],
                      b_ub=-np.ones(len(x)),bounds=[(1,None)]+[(0,None)]*len(x))
        assert opt.success and abs(dual(x)[0]-opt.fun)<5e-11
    # Divergence-free annulus model, with zero current at both walls.
    # H'(rho) = 2 rho (rho^2-1) (4-rho^2).
    from scipy.integrate import quad
    for t in (-.97,0.,.15,.4,.999):
        a,b=math.sqrt(1-t*t),math.sqrt(4-t*t)
        def flow(s):
            return 2*s*(t*t+s*s-1)*(4-t*t-s*s)
        left=quad(flow,-b,-a)[0]
        right=quad(flow,a,b)[0]
        assert abs(left+right)<1e-12 and abs(right-4.5)<1e-12
    # A first eigenmode on a rectangle can saturate both slicing inequalities.
    # A pair of phases sin(2x)sin(y)+i*sin(x)sin(2y) cannot.
    from scipy.integrate import quad_vec
    def costs(t):
        a,b=math.sin(2*t),math.sin(t)
        c,d=2*math.cos(2*t),math.cos(t)
        return np.array([c*c+d*d-(a*c+b*d)**2/(a*a+b*b),3*b*b])
    excess=quad_vec(costs,0.,np.pi)[0]
    assert np.all(excess>0) and abs(excess[1]-1.5*np.pi)<1e-11
    # The constant multiplier threshold changes without unit normals.
    assert dual(np.array([-4.,.6,.7,1.1]))[0]>4
    print('dual LP and cut-off, annular cancellation, two-phase strictness PASS')

def sample(p,h,L,offset=.5):
    a = solve(p)
    err = boundary_and_derivative(a)
    ticks = -L+(np.arange(round(2*L/h)+int(offset==0))+offset)*h
    total = 0.
    jmin = 5.
    loc = 0j
    edge,cut,neg = 5.,0,0
    for i in range(0,len(ticks),32):
        z = ticks[i:i+32,None]+1j*ticks
        mask = (abs(z-centers[0])>1)&(abs(z-centers[1])>1)
        v,vx = field(z[mask],a)
        vals = np.imag(v.conjugate()*vx)
        j = np.full(z.shape, np.inf)
        j[mask] = vals
        if np.min(j)<jmin:
            ii = np.unravel_index(np.argmin(j),j.shape)
            jmin,loc = j[ii],z[ii]
        edge = min(edge,np.min(j[:,[0,-1]]))
        for row in j:
            y,lam = dual(row)
            total += y*h*h
            cut += int(lam==1.)
            neg += int(np.min(row)<0)
    print(f'order={p} h={h} halfwidth={L} offset={offset} wall={err[0]:.2e} '
          f'diff={err[1]:.2e} min={jmin:.8f} x={loc:.4f} '
          f'box_dual={total:.9f} transverse_edge={edge:.6f} lambda1={cut} negcols={neg}')
    return total,jmin

if __name__=='__main__':
    check_dual()
    print('strict pocket floor',2*np.pi*jn_zeros(0,1)[0]**2)
    a,b,c,d = [sample(*par) for par in [(18,.06,15.,0),(24,.06,15.,0),
                                           (24,.03,15.),(24,.05,24.)]]
    assert abs(a[0]-b[0])<1e-5 and abs(a[1]-b[1])<1e-6
    assert max(v[0] for v in (a,b,c,d)) - min(v[0] for v in (a,b,c,d)) < 1.0
    assert all(-.71<v[1]<-.65 and 16<v[0]<20 for v in (a,b,c,d))
    print('PI520 sampled diagnostics PASS. No infinite-exterior or grid error bound.')
