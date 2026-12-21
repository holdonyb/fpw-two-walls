"""Recalculate the worked examples in the two student readers.

Python 3.11, standard library only. The --theta option takes degrees.
Formulas use radians unless marked otherwise. Run in UTF-8.
This is a small-argument calculator, not a Helmholtz solver. The power
series below are meant only for the examples (0 < r < 8, orders 0 to 3).
"""
from argparse import ArgumentParser
from cmath import exp
from math import cos, factorial, fsum, log, pi, sin, sqrt
from math import exp as real_exp


def confirm(got, expected, tolerance=1e-10):
    if abs(got - expected) > tolerance:
        raise ValueError(f'{got!r} disagrees with {expected!r}')


def j(n, r, terms=40):
    # School §2.2. The j-th term is (-1)^j (r/2)^(2j+n) / (j! (j+n)!).
    term = (r / 2)**n / factorial(n)
    parts = [term]
    for k in range(1, terms):
        term *= -(r / 2)**2 / (k * (k + n))
        parts.append(term)
    return fsum(parts)


def first_roots():
    # Brackets in which J1 has opposite signs. The choice of roots is
    # justified in the paper. Bisection here only computes their locations.
    def root(lo, hi):
        sign = j(1, lo)
        if sign * j(1, hi) >= 0:
            raise ValueError('Check root bracket')
        for _ in range(50):
            mid = (lo + hi) / 2
            if j(1, mid) * sign > 0:
                lo = mid
            else:
                hi = mid
        return (lo + hi) / 2
    return root(3.8, 3.9), root(7.0, 7.1)


def directional_average(n):
    # School §6.2. At X=(2,0), e(theta) dot X = 2 cos(theta).
    theta = [2*pi*i/n for i in range(n)]
    return 1j * sum(exp(1j * (t - 2*cos(t))) for t in theta) / n


def modulation(n):
    # School §§8.1–8.2. Remove the target angle from every arrow.
    r = n / 5
    u = [r*cos(2*pi*i/n) - 2*pi*i/n for i in range(n)]
    horizontal = fsum((2 + cos(x))*cos(x) for x in u) / n
    vertical = fsum((2 + cos(x))*sin(x) for x in u) / n
    fixed = fsum(2*cos(x) for x in u) / n
    if n % 2 == 0:
        # The mirror index n/2-i is available exactly for even n.
        confirm(fixed, 0, 2e-9)
        confirm(horizontal, fsum(cos(x)**2 for x in u) / n, 2e-9)
        confirm(vertical, fsum(2*sin(x) for x in u) / n, 2e-9)
        fixed = 0.0  # Display the exact cancellation after checking the numerical sum.
    return fixed, horizontal, vertical


def outgoing(r):
    # Compute H0 and H1 without a special-functions package.
    # DLMF 10.8.E2. Differentiate to obtain Y1 = -Y0' and use
    # H_(n+1)=(2n/r) H_n - H_(n-1) for the two remaining orders.
    gamma = 0.5772156649015329
    ell = log(r/2) + gamma
    harmonic, term = 0.0, 1.0
    series, deriv = [], []
    for k in range(1, 40):
        harmonic += 1/k
        term *= -(r/(2*k))**2
        series.append(harmonic * term)
        deriv.append(2*k/r * harmonic * term)
    j0, j1 = j(0, r), j(1, r)
    y0 = 2/pi * (ell*j0 - fsum(series))
    y1 = 2/pi * (ell*j1 - j0/r + fsum(deriv))
    confirm(j1*y0 - j0*y1, 2/(pi*r), 1e-10/r)
    modes = [complex(j0, y0), complex(j1, y1)]
    for n in (1, 2):
        modes.append(2*n/r * modes[-1] - modes[-2])
    return modes


def disk(h):
    # School §9.3. h sets the desired response, not the physical radius.
    n, r, m = 2000, 400, 5
    target = m * sqrt(r) * h / n
    rho = real_exp(-pi / (2*target))
    isolated = abs(-j(0, rho) / outgoing(rho)[0])
    return target, rho, isolated


def move_walls(a, b):
    # Undergraduate §4 uses radial displacements, not fractional radii.
    ha, hb = outgoing(a), outgoing(b)
    r1, r3 = hb[1]/ha[1], hb[3]/ha[3]
    c = j(0, a) / j(0, b)  # J1'(x)=J0(x) at every positive zero of J1.
    forcing = (j(3, b) - r3*j(3, a))/j(0, b)
    f2 = forcing / (c*(r3-r1.conjugate()))
    g2 = c*r1.conjugate()*f2
    confirm(forcing + g2 - c*r3*f2, 0)
    confirm(g2.conjugate() - c*r1*f2.conjugate(), 0)
    return f2, g2


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--n', type=int, default=500,
                    help='extra number of disk positions, 3 to 1000000')
    ap.add_argument('--theta', type=float, default=45, help='angle in degrees')
    args = ap.parse_args()
    if not (3 <= args.n <= 1_000_000 and -360 <= args.theta <= 360):
        ap.error('use 3 <= n <= 1000000 and -360 <= theta <= 360')
    a, b = first_roots()
    confirm(a, 3.8317059702075)
    confirm(b, 7.0155866698156)
    print('§2.2  逐项加起 / Add one term at a time')
    for n in range(1, 6):
        print(f'  {n:2}   {j(1, 2, n):.9f}')
    print(f'  J1(2) = {j(1, 2):.10f}     a = {a:.8f}   b = {b:.8f}')
    print(f'  面积比 / area ratio = {(b/a)**2:.4f}')
    print('§3.1  两种起伏，八个读数 / Two different waves, eight samples')
    samples = [7, 4, 1, 4, 7, 4, 1, 4]
    angles = [i*pi/4 for i in range(8)]
    for harmonic in (2, 6):
        basis = [cos(harmonic*t) for t in angles]
        for measured, y in zip(samples, basis):
            confirm(4 + 3*y, measured)
        dot = fsum(x*y for x, y in zip(samples, basis))
        square = fsum(y*y for y in basis)
        confirm(dot/square, 3)
        print(f'  n={harmonic}: {dot:.0f}/{square:.0f} = {dot/square:.0f}, '
              f'22.5° -> {4 + 3*cos(harmonic*pi/8):.5f}')
    print('§4.2  两个方向 / Two readings')
    inner = -0.01 / (0.50 - 0.25)
    outer = -(0.50 + 0.25) * inner
    confirm(0.01 + 0.25*inner, 0)
    confirm(0.75*inner + outer, 0)
    print(f'  inner {inner:+.2f}     outer {outer:+.2f}')
    print('§4.4  用旧斜率再试一次 / Reuse the original slope')
    x = 0.
    for turn in range(6):
        print(f'  {turn}   x = {x:.10f}     x + x² = {x + x*x:.10f}')
        x = .01 - x*x
    confirm(x, (sqrt(1.04) - 1)/2)
    r1 = outgoing(b)[1]/outgoing(a)[1]
    shift = .01*(b - a*j(0, a)/j(0, b)*r1)
    confirm(shift, .03246517258)
    print(f'§4.5  同时放大 1% 的一阶效应 / Both radii +1%, linear term = {shift.real:.8f}')
    flux = 2*pi*b*j(0, b)**2
    confirm(flux, 3.97028282713)
    print(f'§5.1  通量系数 / Flux coefficient = {flux:.8f}')
    print('§6.2  四、八、十六个方向 / Directional averages at (2,0)')
    for n, wanted in [(4, 0.454649), (8, 0.576552), (16, 0.57672481)]:
        value = directional_average(n)
        confirm(value, wanted, 5.01e-7)
        print(f'  {n:2}    {value.real:.10f}')
    print('§8.1  未调横向、调后横向与竖向 / Unweighted (h=2) x, modulated x and y')
    table = {50: (.5802, .0869), 100: (.5005, .1337), 500: (.4926, -.1543),
             1000: (.4806, -.1086), 2000: (.5044, -.0184), 10000: (.4937, .0327)}
    for n in sorted(set(table) | {args.n}):
        fixed, x, y = modulation(n)
        if n in table:
            for value, want in zip((x, y), table[n]):
                confirm(value, want, 5.001e-5)
        print(f'  {n:7d}    {fixed:+.6f}    {x:+.6f}    {y:+.6f}')
    print('§9.3  权重、半径、目标、孤立盘 / Weight, radius, target, isolated disk')
    for h, wanted in enumerate([.04975, .09878, .14675], 1):
        target, rho, response = disk(h)
        confirm(response, wanted, 5.001e-6)
        print(f'  {h}   {rho:.4e}    {target:.4f}    {response:.7f}')
    print('§10.1  多趟反馈 / Repeated returns')
    for turns in (1, 2, 3, 8):
        x = 1.5 * fsum((1/16)**i for i in range(turns))
        print(f'  {turns}   x = {x:.10f}   y = {2+x/4:.10f}')
    confirm(x, 1.6, 5e-10)
    print('§10.2  弧长减弦长 / Arc minus chord, N = 1000')
    for gap, want in zip((10, 50, 75, 100), (.0021, .2581, .8696, 2.0569)):
        u = pi*gap/1000
        angle = 400*(u-sin(u))
        confirm(angle, want, 5.01e-5)
        print(f'  {gap:3}   {angle:.4f} rad   {angle*180/pi:.1f}°')
    print('本科 §4  内外壁的绝对位移 / Undergraduate §4, absolute shifts')
    f, g = move_walls(a, b)
    confirm(f, 0.579594+0.898787j, 8e-7)
    confirm(g, 0.570119+0.884094j, 8e-7)
    print(f'  f2 = {f:.8f}   g2 = {g:.8f}')
    for theta in sorted({0, 45, args.theta}):
        factor = 2 * 0.01 * exp(2j * theta * pi/180)
        print(f'  {theta:g}°   {(factor*f).real:+.8f}    {(factor*g).real:+.8f}')
    print('算例核对通过 / Worked examples only. No finite array is certified here.')


if __name__ == '__main__':
    main()
