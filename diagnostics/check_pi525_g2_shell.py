"""PI525. Independent finite stress tests for the local two-wall argument.

No local imports. Does not certify infinite-dimensional smallness or an exact
shape. Signed angular modes use exp(i n theta) with radial functions of |n|.
"""
import numpy as np
from scipy.special import hankel1 as H, jv as J, jn_zeros, jvp, h1vp
from scipy.linalg import solve

a, b = jn_zeros(1, 2)
L = np.log(b/a)
T = 2*L
C = a*jvp(1, a)/jvp(1, b)
R1 = H(1, b)/H(1, a)
assert abs(C-b*R1) < 2e-14
z0 = b*(1-R1**2)
assert abs(z0.imag) < 2e-14 and z0.real > 0


def scaled_hankel(x, n):
    # Entry zero is H_0, the rest are (x/2)^j H_j/(j-1)!.
    s = np.empty(n+1, dtype=complex)
    s[:3] = H(np.arange(3), x)*[1., x/2, x*x/4]
    for j in range(2, n):
        s[j+1] = s[j] - x*x*s[j-1]/(4*j*(j-1))
    assert abs(s[-1]+1j/np.pi) < .0001
    return s


def blocks():
    num = 50000
    w = scaled_hankel(b, num+1)/scaled_hankel(a, num+1)
    n = np.arange(1, num+1)
    assert np.all(np.abs(w[1:]) < np.exp(L)*np.abs(w[:-1]))
    a1, a2 = -C*np.exp(-L)*w[n+1], -C*np.exp(L)*w[n-1].conj()
    t = np.exp(-2*L*n)
    mat = .5*np.stack([a1+b, t*a1+b, a2+b, t*a2+b], axis=1).reshape(num, 2, 2)
    sv = np.linalg.svd(mat, compute_uv=False)
    print("zero mode", z0, "order 1..50000 singular extremes", sv.min(), sv.max())
    assert sv.min() > .01 and sv.max() < 50
    assert max(abs(w[-1]-1), abs(w[-2]-1)) < .001
    for k in range(1, 61):
        assert abs(a1[k-1]+C*np.exp(k*L)*H(k+1, b)/H(k+1, a)) < 2e-11
        assert abs(a2[k-1]+C*np.exp(k*L)*(H(k-1, b)/H(k-1, a)).conjugate()) < 2e-11


def weighted_green():
    n = np.array([1, 5, 19, 91, 512, 4096])[:, None, None]
    x = np.linspace(0, T, 71)[None, :, None]
    y = x.swapaxes(1, 2)
    tau = lambda v: np.minimum(v, T-v)
    lo = np.minimum(x, y)
    hi = np.maximum(x, y)
    # stable expression for the 2*n times conjugated Green kernel
    gw = np.exp(n*(tau(x)-tau(y)-abs(x-y)))*np.expm1(-2*n*lo)*np.expm1(-2*n*(T-hi))
    gw /= -np.expm1(-2*n*T)
    assert gw.min() >= 0 and gw.max() <= 1+2e-12
    lift = np.exp(n*(tau(x)+x-T))*np.expm1(-2*n*x)/np.expm1(-2*n*T)
    assert lift.max() <= 1+2e-12
    print("weighted kernel and Poisson max", gw.max(), lift.max())


def goursat():
    # Direct independent endpoint formula including a nonradial map.
    xx, ww = np.polynomial.legendre.leggauss(140)
    def P(x, d=0):
        return a*(np.exp(x)+(.001+.0005j)*3**d*np.exp(3*x)
                  +(.013-.007j)*(-2)**d*np.exp(-2*x))
    err = 0.
    for sign in [1, -1]:
        for t in np.linspace(.1, 6.2, 17):
            sig = sign*L
            x = L-sig*xx+1j*t
            p0, p1 = P(L+sig+1j*t), P(L-sig+1j*t)
            y, dy = P(x), 1j*P(x, 1)
            v = np.exp(1j*y.real)
            r = np.sqrt((y-p1)*(y-p0).conj())
            R = J(0, r)
            Rt = -.5*J(1, r)/r*(dy*(y-p0).conj()+(y-p1)*dy.conj())
            radial = -1j*(R*1j*dy.real-Rt)*v
            G = .5*(np.exp(1j*p0.real)+np.exp(1j*p1.real)-sig*ww@radial)
            exact = np.exp(.5j*(p1+p0.conjugate()))
            err = max(err, abs(G-exact)/(1+abs(exact)))
    print("two separated angular endpoints on a plane wave", err)
    assert err < 2e-10


def eval_g(g, x, theta, grad=False):
    n = np.arange(-len(g)//2+1, len(g)//2+1)
    coef = np.exp(n*x)*g
    if grad:
        coef = (n+1)*coef
    return a*np.exp(x+1j*theta)*(1+np.exp(1j*np.outer(theta, n))@coef)


def base(z, e, dz=None):
    r, t = abs(z), np.angle(z)
    if dz is None:
        return J(1, r)*np.exp(1j*t)+e*np.exp(1j*z.real)
    dr, dt = r*(dz/z).real, (dz/z).imag
    return ((jvp(1, r)*dr+1j*J(1, r)*dt)*np.exp(1j*t)
            +1j*dz.real*e*np.exp(1j*z.real))


def mult(z, m, dz=None):
    r, t = abs(z[:, None]), np.angle(z[:, None])
    j = abs(m)
    amp = np.exp(1j*m*t)/H(j, a)
    if dz is None:
        return amp*H(j, r)
    dr, dt = r*(dz/z).real[:, None], (dz/z).imag[:, None]
    return amp*(h1vp(j, r)*dr+1j*m*H(j, r)*dt)


def wall(g, e=0., degree=28, check=False):
    # Solve a finite interior-wall interpolation problem again at each g.
    # Flux and wall errors are sampled on a different grid.
    m = np.arange(-degree, degree+1)
    t = 2*np.pi*np.arange(m.size)/m.size
    z = eval_g(g, 0., t)
    c = solve(mult(z, m), -base(z, e))
    t = 2*np.pi*(np.arange(181)+.187)/181
    z = eval_g(g, L, t)
    V = base(z, e)+mult(z, m)@c
    fac = np.exp(-1j*t)/jvp(1, b)
    n = np.arange(-(len(g)//2), len(g)//2+1)
    F = (np.exp(-1j*np.outer(n, t))@(V*fac))/t.size
    if not check:
        return F
    z0 = eval_g(g, 0., t)
    dz = eval_g(g, L, t, True)
    dV = base(z, e, dz)+mult(z, m, dz)@c
    aux = (max(abs(V)), max(abs(base(z0, e)+mult(z0, m)@c)),
           abs(np.mean(V.conjugate()*dV).imag), np.mean(dV*np.exp(-1j*t)).real)
    return F, aux


def jac(g):
    n = np.arange(-(len(g)//2), len(g)//2+1)
    h = .5*(g+g[::-1].conj())
    u = np.exp(n*L)*g
    ell = .5*(u+u[::-1].conj())
    return b*ell-C*H(abs(n+1), b)/H(abs(n+1), a)*h


def inv(f):
    k = len(f)//2
    out = np.zeros_like(f)
    out[k] = f[k].real/z0.real
    for j in range(1, k+1):
        data = np.array([f[k+j], f[k-j].conjugate()])*np.exp(j*L)
        Q = -C*np.exp(j*L)
        h, y = np.linalg.solve([[Q*H(j+1, b)/H(j+1, a), b],
                                [Q*(H(j-1, b)/H(j-1, a)).conjugate(), b]], data)
        out[k+j] = 2*(y-h)/np.expm1(2*j*L)
        out[k-j] = (2*h-out[k+j]).conjugate()
    return out


def stress():
    rng = np.random.default_rng(525)
    k = 6
    n = np.arange(-k, k+1)
    g = (rng.normal(size=n.size)+1j*rng.normal(size=n.size))*np.exp(-T*np.maximum(n, 0))*.15
    g[k] = .24
    p = jac(g)
    assert max(abs((inv(p)-g)*np.exp(T*np.maximum(n, 0)))) < 1e-11
    step = 2e-6
    fd = (wall(g*step)-wall(-g*step))/(2*step)
    print("two-wall directional derivative scaled discrepancy", max(abs(fd-p)*np.exp(L*abs(n))))
    assert max(abs(fd-p)*np.exp(L*abs(n))) < 1e-6
    # Negative control from the first run. This much larger perturbation
    # and 28 outgoing modes are insufficient for inner-wall convergence.
    k = 10
    g = np.zeros(2*k+1, dtype=complex)
    e = .002+.001j
    for it in range(9):
        g -= inv(wall(g, e))
    f_bad, aux_bad = wall(g, e, check=True)
    print("negative control: (g=10, outgoing=28) interior interpolation misses wall", aux_bad[1])
    assert aux_bad[1] > 1e-4
    # Small true perturbation including complex constant Fourier coefficient.
    for k in [5, 10, 15, 20]:
        g = np.zeros(2*k+1, dtype=complex)
        e = 2e-5+1e-5j
        for it in range(6):
            f = wall(g, e, degree=64)
            g -= inv(f)
        f, aux = wall(g, e, degree=64, check=True)
        print("truncation", k, "omitted Im(F0)", f[k].imag, "outer,inner,flux,factor", aux)
        assert aux[1] < 2e-11 and aux[2] < 1e-11 and abs(aux[3]) > .5
        if k == 20:
            assert aux[0] < 3e-11 and abs(f[k]) < 1e-12
            _, refined = wall(g, e, degree=85, check=True)
            print("holdout on 85 outgoing modes", refined)
            assert refined[1] < aux[1] and refined[0] < 3e-11


if __name__ == "__main__":
    blocks()
    weighted_green()
    goursat()
    stress()
    print("PASS diagnostic only, no mathematical gate decided")
