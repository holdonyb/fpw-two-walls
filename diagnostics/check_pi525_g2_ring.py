"""Independent PI525 finite multipole stress. No local imports.
The following tests check signs, optical energy and rates on finite models.
Neither finite collocation nor the scalar FFT model is the existence proof.
"""
import numpy as np
from scipy.special import jv, hankel1, jn_zeros
from scipy.sparse.linalg import LinearOperator, gmres

pi = np.pi
gamma = np.sqrt(2/pi)*np.exp(-1j*pi/4)
rms = lambda y: np.linalg.norm(y)/np.sqrt(y.shape[0])


def geometry(N, M):
    R = N/5
    t = (2*pi/N)*np.arange(N)
    h = 2+np.cos(t-R*np.cos(t))
    radii = np.exp(-pi*N/(2*M*np.sqrt(R)*h))
    assert 2*radii.max() < 2*R*np.sin(pi/N)
    return R, t, radii, h


def exact_modes(N, M, cap):
    # Signed modes in each local frame. Solve the complete coupled Graf
    # equations within the finite angular truncation. No replacement of
    # a nonconstant circle density by its mean.
    R, t, rho, h = geometry(N, M)
    y = R*np.exp(1j*t)
    m = np.arange(-cap, cap+1)
    size = N*len(m)
    J = jv(m, rho[:, None])
    H = hankel1(m, rho[:, None])
    assert np.max(abs(1/(J*H)[:, :cap])) < 5*cap
    orders = m[None, :]-m[:, None]
    v = R*(1-np.exp(1j*t[1:]))
    phases = np.exp(1j*(orders*np.angle(v[:, None, None])-m*t[1:, None, None]))
    ker = np.zeros((N, m.size, m.size), dtype=complex)
    ker[1:] = hankel1(orders, abs(v[:, None, None]))*phases
    fft = N*np.fft.ifft(ker, axis=0)
    def apply(dens):
        coeff = np.fft.fft(J*dens.reshape(J.shape), axis=0)
        inc = np.fft.ifft(np.einsum('jmn,jn->jm', fft, coeff), axis=0)
        return (dens+np.ravel(inc/H))
    p = np.exp(1j*(y.real[:, None]+(pi/2+t[:, None])*m))
    op = LinearOperator((size, size), matvec=apply, dtype=complex)
    mu, code = gmres(op, -(p/H).ravel(), rtol=1e-13, atol=0, restart=min(100, size))
    assert code == 0
    mu = mu.reshape(J.shape)
    c = mu*J
    # Independent direct-space check of the total field at fresh points,
    # including genuine nonzero source modes. Avoid coordinate cancellation
    # at a tiny target disk by computing its own radius exactly.
    defect = 0.
    for i in [0, 1, N//6, N//4, N//3, 2*N//3, np.argmax(rho)]:
        for beta in [0.24, 2.202, 4.92]:
            offset = rho[i]*np.exp(1j*(beta+t[i]))
            xy = y[i]+offset
            dist = xy-y
            dist[i] = offset
            field = np.exp(1j*xy.real)+np.sum(c*hankel1(m, abs(dist[:, None]))*
                    np.exp(1j*m*(np.angle(dist)-t)[:, None]))
            defect = max(defect, abs(field))
    # Far-field angular average with the phase of the common Hankel removed.
    dirs = np.arange(4*N)*(2*pi/(4*N))
    ff = np.zeros(dirs.shape, complex)
    for j in range(0, len(dirs), 128):
        diff = dirs[j:j+128, None]-t
        amp = np.zeros(diff.shape, complex)
        for n in m:
            amp += np.exp(1j*n*(diff-pi/2))*c[None, :, cap+n]
        ff[j:j+128] = np.sum(np.exp(-1j*R*np.cos(diff))*amp, axis=1)
    energy = abs(np.mean(abs(ff)**2)+ff[0].real)/(1+abs(ff[0]))
    sig = rms(np.delete(mu, cap, axis=1))
    print('full finite modes', N, cap, 'sigma', sig, 'wall', defect, 'optical', energy)
    assert defect < 3e-10 and energy < 3e-10
    return sig


def scalar_system(N, M, max_order=5):
    R, t, rho, h = geometry(N, M)
    # A distinct model for large-N rate tests. Include all interactions of
    # the center monopoles, ignore exponentially small nonconstant densities.
    col = np.zeros(N, dtype=complex)
    col[1:] = hankel1(0, 2*R*np.sin(.5*t[1:]))
    eig = np.fft.fft(col)
    op_norm = abs(eig).max()
    assert op_norm < 2*N**(1/3)
    x = np.array([0j, .4+.8j, -2.51+.11j, 5.2-1.6j, 9.75+.2j])
    target = jv(1, abs(x))*np.exp(1j*np.angle(x))
    src = np.exp(1j*R*np.cos(t))
    # Check each surviving angular factor against direct evaluation.
    sign = -M*gamma*np.exp(1j*R)/2
    approx = np.array([2j*np.mean(src*h*np.exp(-1j*(z*np.exp(-1j*t)).real)) for z in x])
    born = max(abs(approx-target))
    assert born*np.sqrt(N) < 18
    # Nontrivial feedback: circular central obstacle under returned regular modes.
    if max_order is None:
        print('norm and focus', N, op_norm/N**(1/3), born)
        return
    a = jn_zeros(1, 1)[0]
    m = np.arange(-max_order, max_order+1)
    ar = hankel1(m, R)
    phase = np.exp(1j*np.outer(t,m))
    center = phase*(-ar*jv(m, a)/hankel1(m, a))
    # Solve on the small disk centers with the physical signs fixed by (8).
    # b is the coefficient of H_0 itself (mu*J_0).
    diagonal = 1+1j*(2/pi)*(np.log(rho/2)+np.euler_gamma)
    assert rho.max() < 1e-10
    assert op_norm/min(abs(diagonal)) < .925
    def interaction(b):
        return np.fft.ifft(np.fft.fft(b, axis=0)*eig[:, None], axis=0)
    incoming = np.column_stack([src, center])
    b = -incoming/diagonal[:, None]
    for it in range(80):
        new = -(incoming+interaction(b))/diagonal[:, None]
        if rms(new-b) <= 1e-13*rms(b):
            b = new
            break
        b = new
    assert rms(b*diagonal[:, None]+interaction(b)+incoming) < 1e-10
    # H0(|x-y|)=sum H_m(R)J_m(|x|) exp(im(arg x-arg y)).
    op = ar[:, None]*(phase.conj().T@b)
    fp = (1j**m+op[:, 0])/sign
    T = op[:, 1:]
    effective = np.linalg.solve(np.eye(len(m))-T, fp)
    both = b[:, 0]+b[:, 1:]@(sign*effective)
    selfcheck = max(abs(effective*sign-(1j**m+ar*(phase.conj().T@both))))
    assert selfcheck < 1e-10
    h0 = b[:, 0]
    # plane-wave optical equality for the solved scalar system
    reA = np.fft.ifft(eig.real*np.fft.fft(h0))
    power = abs(np.vdot(h0, h0+reA+src).real)
    assert power < 3e-9
    err = max(abs((fp-1j**m/sign)-(m == 1)))
    coef = np.linalg.norm(T, 2)
    print('scalar', N, 'A/N^1/3', op_norm/N**(1/3), 'directed', born,
          'all mean interactions', err, 'feedback norm', coef, 'loop', selfcheck, 'optical', power)
    return coef, err


if __name__ == '__main__':
    sig = [exact_modes(n, 3, 7) for n in [128, 256, 512, 1024]]
    assert np.all(np.diff(sig) < 0)
    scalar_system(524288, 1.5, None)
    stats = [scalar_system(n, 1.5) for n in [4096, 16384, 65536]]
    assert stats[-1][0] < .04 and stats[-1][1] < .15
    print('PASS finite diagnostics only')
