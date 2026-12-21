# Nonuniqueness in planar sound-soft scattering from a single plane wave

[中文](paper.zh.md) · [Full paper (21 pages)](../paper/Yin-Nonuniqueness-Planar-Scattering.pdf) · [Short PDF](paper.en.pdf) · [TeX](tex/paper.en.tex) · [Index / 目录](README.md)

**Abstract.** Fix a wavenumber and an incident direction in two dimensions. We construct two distinct finite multi-component sound-soft obstacles with connected exteriors. Within each obstacle the component closures are disjoint and the boundaries are regular real-analytic Jordan curves. Under illumination by the same unit plane wave, the two obstacles generate identical fields in their common exterior domain. The construction first finds two nodal boundaries simultaneously near a local regular wave, and then synthesizes the required local incident wave using a ring of finitely many passive disks. Sharp bandwidth estimates make the shape equation invertible in an infinite-dimensional space, while the interactions among the disks are controlled by uniform discrete oscillatory sum estimates. Finally, a contraction mapping closes the multiple scattering between the center and the disk array. The construction uses shared components and leaves the single-domain case undecided.

## 0 Scattering problem and main theorem

Let $`D\subset\mathbb R^2`$ be a nonempty finite union of bounded Jordan domains with pairwise disjoint closures and regular real-analytic boundaries. Given $`k_0>0`$ and $`d_0\in S^1`$, let $`E_D=\mathbb R^2\setminus\overline D`$. The total field $`U_D=e^{ik_0 d_0\cdot x}+s_D`$ satisfies

```math
(\Delta+k_0^2)U_D=0\quad\text{in }E_D,\qquad U_D|_{\partial D}=0 .
```

The scattered field satisfies the uniform Sommerfeld radiation condition $`\sqrt r(\partial_r-ik_0)s_D(r\omega)\to0`$. We refer to the complex coefficient in $`s_D(r\omega)=e^{ik_0r}r^{-1/2}(F_D(\omega)+o(1))`$ as the far-field pattern, with the remainder uniform in $`\omega\in S^1`$. Equality of fields in a neighborhood of infinity implies equality of far-field patterns under any common normalization.

**Context.** Classical uniqueness arguments with many illuminations produce linearly independent Dirichlet eigenfunctions in a difference region. See [Colton and Kress, Section 2](https://num.math.uni-goettingen.de/kress/looking-back.pdf) for this argument. One illumination directly supplies only one complex field. Geometry also matters. [Alessandrini and Rondi](https://arxiv.org/abs/math/0307004) establish uniqueness for polyhedral scatterers from one measurement. Here the curved boundaries are chosen to enclose a shell carrying an eigenfunction whose normal data agree with the exterior field.

**Theorem.** For any given $`k_0>0`$ and $`d_0\in S^1`$, we construct two distinct finite unions $`D_-=B\sqcup H`$ and $`D_+=B\sqcup O`$, where $`H\Subset O`$ and $`B`$ is a nonempty finite union of open disks with pairwise disjoint closures at a positive distance from $`\overline O`$. All the boundary components are regular real-analytic Jordan curves. The two total fields for a single unit incident plane wave coincide pointwise outside the larger obstacle. In particular, the complex far-field patterns are equal at all angles. We allow any finite number of components and compare actual open sets in a common coordinate system. The strict nesting applies to the central component. The two open sets satisfy $`D_-\subsetneq D_+`$, whereas $`\overline{D_-}\not\subset D_+`$ due to the shared disk boundaries.

The construction selects a sufficiently large finite number of small disks. We do not provide a minimum number, manufacturing tolerances, or interval certificates for a specific finite set of parameters. Exact zeros are never replaced by numerical zeros. The proof below does not rely on numerical simulations.

Write $`e_x=(1,0)`$. Choose $`Q\in SO(2)`$ such that $`Qe_x=d_0`$, and use $`X=k_0 Q^T x`$ to normalize to $`k=1,\ d=e_x`$. Hereafter we use $`X\in\mathbb R^2\simeq\mathbb C`$, the incident wave $`p(X)=e^{iX_1}`$, the outgoing functions $`H_n=H_n^{(1)}`$, and the fundamental solution $`G(X,Y)=iH_0(|X-Y|)/4`$. The angular Fourier convention is $`f=\sum f_n e^{in\theta}`$ with the normalized measure $`d\theta/(2\pi)`$. Real analyticity in parameters is understood in the sense of real Banach spaces. On the circle, $`H^s`$ is defined using the weight $`\langle n\rangle^s`$. For the self-interaction of the disks, we switch to the kernel $`H_0`$ and the average over the source angle, with all coefficients recomputed under this convention.

The strategy is to first establish a stable problem with two nodal boundaries in a local regular background, and then synthesize this background using actual sound-soft small disks. The target Fourier mode $`J_1(r)e^{i\theta}`$ appears only at the base point of the local inverse map. Ultimately only $`p`$ is launched. The key to the local selection is to lock the **exact** exponential bandwidth between the two boundaries. The key to the small-disk construction is to control the interactions across all angular Fourier modes, increase the number of disks after fixing the focusing strength, and finally close the feedback loop with a finite number of disks.

![The same array of dark disks surrounds two different central domains. The dashed curve is a second nodal curve in A. The shapes, disk count, radii and spacing are schematic.](figures/geometry.en.png)

*The same array of dark disks surrounds two different central domains. The dashed curve is a second nodal curve in A. The shapes, disk count, radii and spacing are schematic.*

## 1 Two nodal boundaries for a local incident field

Let $`a=j_{1,1},\ b=j_{1,2},\ L=\log(b/a),\ T=2L,\ A=ae^T`$. Write

```math
v_0(X)=J_1(|X|)e^{i\arg X},\qquad
\mathcal V=\{v\in L^2(B_{4A}):(\Delta+1)v=0\text{ distributionally}\}.
```

which is a closed subspace. Fix an integer $`s\ge6`$. Let $`\mathcal X`$ be given by

```math
g(\xi)=\sum_{n\in\mathbb Z} g_ne^{n\xi},\quad g_0\in\mathbb R,\qquad
\sum_n \langle n\rangle^{2s}(1+e^{2nT})|g_n|^2<\infty
```

with $`\langle n\rangle=(1+n^2)^{1/2}`$. Define

```math
P_g(\xi)=ae^\xi(1+g(\xi)),\quad \xi=x+i\theta,\quad 0\le x\le T .
```

whose endpoint traces are both in $`H^s`$ and which is holomorphic in the interior. On a small ball, $`P_g`$ is an orientation-preserving conformal embedding from the cylinder into a planar annulus. In fact, the displacement relative to $`ae^\xi`$ has a small $`C^1`$ norm, and can be extended radially at both ends by multiplying the endpoint displacements by smooth cutoffs toward the origin and outward to obtain a displacement on the whole plane with Lipschitz constant less than 1, vanishing near $`2A`$. The identity plus the displacement is a bi-Lipschitz homeomorphism. Equality of first derivatives is unnecessary at the cutoff junctions. Denote the domains enclosed by $`P_g(i\theta),P_g(L+i\theta)`$ as $`H_g,O_g`$ respectively, so that $`\overline H_g\subset O_g\Subset B_{2A}`$.

For $`v\in\mathcal V`$, denote by $`s_g[v]`$ the exterior outgoing solution with inner boundary value $`-v|_{\partial H_g}`$. In $`B_{4A}\setminus\overline H_g`$, write $`U=v+s_g[v]`$ and $`V(x,\theta)=U(P_g(x+i\theta))`$. There is no need to regard $`v`$ as an outgoing or incident solution on the whole plane.

**Local Proposition.** Within a fixed small neighborhood of $`v_0`$, there exists a unique small $`g=\mathcal G(v)`$ such that $`V(L,\cdot)=0`$. The map $`\mathcal G`$ is real analytic with $`\mathcal G(v_0)=0`$. If $`v`$ is also regular on a larger concentric ball, then both the inner and outer boundaries are real analytic. The proof is divided into the following four steps.

### 1.1 Analytic dependence and the second endpoint trace

Pull back the physical exterior problem on the fixed annulus $`a<|X|<2A`$. The Fourier modes of the exterior outgoing Dirichlet-to-Neumann map on the outer circle are $`\lambda_n=H'_n(2A)/H_n(2A)`$. By the Wronskian, $`\Im\lambda_n>0`$. Nicholson's integral gives $`\Re\lambda_n<0`$, while large-order asymptotics and recurrence relations yield $`\lambda_n=O(1+|n|)`$. On the space $`H^1`$ with zero inner trace, the base-point weak form

```math
\int(\nabla u\cdot\nabla\bar\varphi-u\bar\varphi)-\langle\Lambda u,\bar\varphi\rangle_{\partial B_{2A}}
```

becomes coercive after adding $`2\int u\bar\varphi`$, and the removed term is compact. Any element in the kernel has zero outer trace by taking the imaginary part, and consequently vanishes identically by its zero outer normal derivative and the mode-by-mode ODEs. By the Riesz representation theorem, the bounded coercive form obtained after adding this term yields an operator with closed range and trivial adjoint kernel. Compactness follows from the compact embedding $`H^1\hookrightarrow L^2`$ on the bounded annulus, and the Fredholm alternative for compact perturbations then yields a bounded inverse for the original form. The pairing on the outer circle is the $`H^{-1/2},H^{1/2}`$ duality, and the angular Fourier mode outgoing quotients arise from the unique exterior extension via $`H_n(r)/H_n(2A)`$ outside the disk. For large positive orders, $`H_n'/H_n=H_{n-1}/H_n-n/r`$ with the first term being $`O(1/n)`$, and the quotients for negative orders are identical. The sign of the real part follows by direct differentiation of the positive Nicholson kernel in Section 1.3, while the imaginary part is $`2/(\pi r |H_n(r)|^2)>0`$.

The extension outside the disk can first be taken over finitely many modes. For any fixed $`R'>r_0=2A`$, on $`r_0\le r\le R'`$, the mode $`u_n=f_nH_{|n|}(r)/H_{|n|}(r_0)`$ satisfies

```math
|u_n|+(1+|n|)^{-1}|u'_n|\le C_{R'}|f_n|(r_0/r)^{|n|}.
```

Here the modulus bound refers to the normalized quotient $`|H_n(r)/H_n(r_0)|\le 1`$. Both this bound and the sign of the real part of the logarithmic derivative also follow directly from Nicholson's integral. To verify the uniformity of the bound above, the [power series](https://dlmf.nist.gov/10.2.E2) for $`J_n`$ gives $`J_n(r)=(r/2)^n(1+O_{R'}(1/n))/n!`$. For sufficiently large $`n`$, using the Wronskian and the [recurrence](https://dlmf.nist.gov/10.6.E2) we write

```math
Y_n/J_n-Y_{n-1}/J_{n-1}=-2/(\pi r J_n J_{n-1}).
```

Since the ratio of moduli of successive increments is $`O_{R'}(n^{-2})`$, summing from a fixed large order makes the final term uniformly dominant. This yields $`H_n(r)=-(i/\pi)(n-1)!(2/r)^n(1+O_{R'}(1/n))`$, and the derivative recurrence then gives the desired bound. Because $`\int_{r_0}^{R'}(r_0/r)^{2|n|}dr\le C_{R'}/(1+|n|)`$, the extension of $`f\in H^{1/2}`$ converges in $`H^1`$ on each such outer annulus, and the normal derivative trace converges in $`H^{-1/2}`$. Passing to the limit in both traces within the exterior Green representation of the finite sums yields the sum of compactly supported outgoing single- and double-layer potentials, which satisfies the Sommerfeld condition.

Taking the scattered field as the unknown, we first apply a fixed bounded lifting to the inner trace $`-v\circ P_g(i\cdot)`$. Let $`B_g`$ be the Jacobian matrix of the bi-Lipschitz map above, so that the gradient coefficient matrix is $`(\det B_g)B_g^{-1}B_g^{-T}`$ and the mass coefficient is $`\det B_g`$. They depend real-analytically on $`g`$ with values in $`L^\infty`$, while the outer boundary remains fixed. The perturbative inverse is given by a Neumann series. This step holds at $`J_1(a)=0`$ as well.

Here and below, we use the uniform control of the pointwise values and derivatives of $`v`$ in $`B_{3A}`$ by $`\|v\|_{\mathcal V}`$. For instance, choosing a fixed circle between $`3A`$ and $`4A`$, interior elliptic estimates control the Cauchy data on this circle, and we apply the Green representation inside it. The kernel is real analytic at observation points away from the source circle, with uniform geometric Taylor bounds. Consequently, substituting $`P_g`$ near the base state for the observation point yields a map that is bounded and linear in $`v`$ and real analytic in $`g`$, whether valued in $`H^1`$ on the cylinder or in $`H^s`$ on a fixed latitude circle. Specifically, taking at most $`s`$ tangential derivatives of the Taylor coefficients on the compact base-state image introduces only a fixed polynomial factor in the order, which is absorbed into a slightly larger geometric constant before applying the Sobolev algebra property. The dependence of the scattered field is obtained after pulling back, without ever assuming differentiability of Sobolev compositions with moving inverse maps. Thus $`V`$ is real analytic with values in $`H^1`$ on the cylinder, and

```math
V(0)=0,\qquad -(\partial_x^2+\partial_\theta^2)V=C_g V,\qquad C_g=|P'_g|^2 .
```

At the outer endpoint $`Z=V(T,\cdot)`$, full $`H^s`$ control is required, as the standard trace from $`H^1`$ is insufficient. From the equation above, $`V_x(0)`$ is a real-analytic weak normal derivative trace in $`H^{-1/2}`$, taken in the direction of increasing $`x`$. For a given $`\psi\in H^{1/2}`$, choose $`\Psi\in H^1`$ with inner trace $`\psi`$ and zero outer trace. In bilinear notation,

```math
\langle V_x(0),\psi\rangle=
-\int_{(0,T)\times\mathbb T}
(\nabla V\cdot\nabla\Psi-C_g V\Psi)\,dx\,d\theta .
```

where the minus sign on the right-hand side comes from the outward normal $`-\partial_x`$ at the inner boundary of the cylinder. The equation ensures independence from the choice of lifting. The lifting may be chosen mode by mode as $`\psi_n e^{-|n|x}`$ multiplied by a cutoff vanishing near the other end, and integrating mode by mode gives boundedness. Since $`\partial_{\nu_{H_g}}U\,ds=V_x(0,\psi)d\psi`$, subtracting the interior representation for $`v`$ from the outgoing representation gives

```math
s_g[v](X)=-\int_0^{2\pi}G(X,P_g(i\psi))V_x(0,\psi)\,d\psi,\qquad X\notin\overline H_g . \tag{1}
```

which is understood as a weak pairing with the normal pointing into the exterior of the inner obstacle. One may first apply the exterior representation to the scattered field and then add the vanishing Green integral of the interior regular solution $`v`$ evaluated at exterior observation points, so $`v`$ does not need to be defined outside the ball. For $`X=P_g(T+i\theta)`$, the two curves lie at a positive distance, and the kernel takes values real-analytically in the mixed space $`H_\theta^s H_\psi^1`$. This follows from the two-point Taylor expansion across the compactly separated base-state curves together with algebra estimates in each variable separately. Hence $`Z\in H^s`$ depends real-analytically on the data. Similarly, physical derivatives of any fixed finite order may be taken on $`x=L`$. Furthermore, (1) implies that, uniformly on a small ball of shapes,

```math
\sup_{|X|\ge R-1}(|s_g[v](X)|+|\nabla s_g[v](X)|)
\le C R^{-1/2}\|v\|_{\mathcal V},\quad R\gg1 . \tag{2}
```

The same bound holds for the first shape differential upon multiplying the right-hand side by the norm of the shape increment. Source and observation derivatives of any fixed finite order applied to the far-zone Hankel kernel remain $`O(R^{-1/2})`$, which suffices to control the pairing and its derivatives.

### 1.2 Exact bandwidth at the midpoint

Let $`d(x)=\min(x,T-x)`$. For functions with continuous mode coefficients, we introduce the norm

```math
\|f\|_{\mathcal B_q}^2=\sum_n\langle n\rangle^{2q}
\left(\sup_{0\le x\le T} e^{|n|d(x)} |f_n(x)|\right)^2 .
```

The resulting space is a Banach algebra when $`q>1/2`$. After applying the exponential weight mode by mode, products are majorized by the convolution of two nonnegative sequences. Boundedness follows from $`\langle j+l\rangle^q\le C_q(\langle j\rangle^q+\langle l\rangle^q)`$, $`\ell_q^2\hookrightarrow\ell^1`$, and Young's inequality. Because each Fourier mode of $`P_g`$ grows or decays exponentially in a single direction, we have $`P_g\in\mathcal B_s,\ P'_g\in\mathcal B_{s-1}`$, so $`C_g`$ maps real-analytically into $`\mathcal B_{s-1}`$, while $`C_0=a^2e^{2x}`$ has no angular dependence.

Fix a sufficiently large integer $`K`$. The low-mode part $`V_<`$ is taken directly as the projection of the physical solution onto $`|n|\le K`$, and by $`H^1_x\hookrightarrow C_x`$ it is real analytic in $`\mathcal B_s`$. Let $`G_>`$ on $`|n|>K`$ be the zero-Dirichlet inverse of $`-\partial_x^2+n^2`$ at both endpoints, and zero on the remaining modes. Its positive kernel does not exceed $`e^{-|n||x-y|}/(2|n|)`$. By $`|d(x)-d(y)|\le|x-y|`$, the weighted integral operator on each mode has norm at most $`T/(2|n|)`$. Consequently $`G_>:\mathcal B_{s-1}\to\mathcal B_s`$ is uniformly bounded, and

```math
\|G_>C_0\|_{\mathcal B_s\to\mathcal B_s}
\le T\sup C_0/(2(K+1)).
```

We first choose $`K`$ large enough that the right-hand side is less than $`1/4`$, and then take the ball of shapes small enough that $`\|G_>(C_g-C_0)\|_{\mathcal B_s\to\mathcal B_s}<1/4`$. The high-mode harmonic lifting $`E_>Z`$ of the outer endpoint data has multiplier satisfying $`\sinh(|n|x)/\sinh(|n|T)\le e^{-|n|(T-x)}`$. Therefore

```math
W=E_>Z+G_>\{C_g(V_<+W)\} \tag{3}
```

has a unique solution in $`\mathcal B_s`$ depending real-analytically on the data. The physical high-mode part also satisfies (3) in unweighted $`L^2`$. The difference between the two high-mode solutions satisfies a fixed-point equation for the unweighted operator, whose operator norm is at most $`\|C_g\|_\infty/(K+1)^2<1`$. Thus the two coincide in unweighted $`L^2`$. Since both the $`H_x^1`$ representative and the $`\mathcal B_s`$ representative of each mode are continuous, equality extends to every $`x`$, including $`x=L`$. There is no need to assume invertibility of the Dirichlet operator on the entire artificial annulus. Since $`d(L)=L`$,

```math
\mathcal F(g,v)= e^{-i\theta}V(L,\theta)/J'_1(b)
\quad\text{is real analytic into}\quad
\mathcal Y=\ell^2(\langle n\rangle^{2s}e^{2L|n|}) . \tag{4}
```

where a fixed frequency shift is bounded on this space. The proof uses only the equation on the real cylinder.

### 1.3 A real-linear inverse and a scalar remainder

Let $`\Pi`$ remove only the imaginary part of the zero mode. At $`(0,v_0)`$ the scattered field vanishes identically. Still denoting the shape increment by $`g`$, set $`h=\Re g(i\theta),\ l=\Re g(L+i\theta)`$. Since the angular derivatives vanish on both boundaries at the base state, the linearized Dirichlet value of the scattered field on the inner boundary is $`-aJ_1'(a)h e^{i\theta}`$. When differentiating the pulled-back scattering equation, the variation of the coefficients multiplies the zero base-state solution, leaving no volume term. The motion of the outer boundary itself contributes an additional $`b l`$. Writing the output variation with the partial derivative $`D_g\mathcal F`$, we have

```math
\delta\mathcal F_n=b l_n-C R_{|1+n|}h_n,\qquad
C=aJ'_1(a)/J'_1(b),\qquad R_j=H_j(b)/H_j(a). \tag{5}
```

For each $`n>0`$, set $`x_n=\bar g_{-n},\ y_n=e^{2nL}g_n`$. Then $`2(h_n,e^{nL}l_n)=(x_n+e^{-2nL}y_n,x_n+y_n)`$, and this transformation and its inverse are uniformly bounded. Using $`(h_n,e^{nL}l_n)`$ as input coordinates, order the output as $`e^{nL}(\delta\mathcal F_n,\overline{\delta\mathcal F_{-n}})`$. The two rows of the matrix are $`(-C e^{nL}R_{n+1},b),(-C e^{nL}\bar R_{n-1},b)`$.

The key to verifying invertibility is the inequality $`|R_{j+1}|<|R_j|`$. By [Nicholson's integral](https://dlmf.nist.gov/10.9.E30), $`|R_j|^2`$ is the expectation of $`K_0(2b\sinh t)/K_0(2a\sinh t)`$ with respect to a density proportional to $`K_0(2a\sinh t)\cosh(2jt)`$. By [the integral for $`K_\nu`$ ](https://dlmf.nist.gov/10.32.E9), we have $`q(x)=xK_1(x)/K_0(x)>x`$, and the differential equation gives $`q'=(q^2-x^2)/x>0`$. Thus the integrand ratio is strictly decreasing, whereas the ratio of adjacent densities is strictly increasing. The double-integral covariance identity then yields the strict inequality. By [the large-order asymptotics for fixed positive argument](https://dlmf.nist.gov/10.19.E2), $`e^{nL} R_{n\pm1}\to e^{\mp L}`$. The first entries of the two rows differ by a quantity uniformly bounded away from zero, so the matrices and their inverses are uniformly bounded. For the zero mode, $`h_0=l_0=g_0`$ is real. By [the Wronskian](https://dlmf.nist.gov/10.5.E2), $`R_1=Y_1(b)/Y_1(a)=C/b`$ is real, $`\delta\mathcal F_0=b(1-R_1^2)g_0`$, and $`|R_1|<1`$ follows from the same positive-kernel integral. Hence $`D_g(\Pi\mathcal F):\mathcal X\to\Pi\mathcal Y`$ is a bounded real isomorphism.

To see that this local inversion involves no additional compatibility condition, set $`D=D_g(\Pi\mathcal F)(0,v_0)`$. The real-analytic map $`g\mapsto g-D^{-1}\Pi\mathcal F(g,v)`$ has zero shape derivative at the base point. On a sufficiently small closed ball and a corresponding neighborhood of the background, it maps the ball into itself with shape derivative norm at most $`1/2`$. Since the real-analytic power series remains convergent on a smaller ball in the complexification of the real Banach space, the same contraction iteration converges locally uniformly, and Morera's theorem via line integrals shows that the limit is analytic. This provides the required analytic implicit function theorem. Thus there is a unique small solution $`g=\mathcal G(v)`$, leaving only $`\mathcal F=i c`$ with $`c\in\mathbb R`$. Applying Green's identity in $`0<x<L`$, where the inner boundary trace vanishes and the potential is real, gives

```math
0=\Im\int_0^{2\pi}\overline{V(L,\theta)}\,V_x(L,\theta)d\theta
=-cJ'_1(b)\Re\int_0^{2\pi}e^{-i\theta}V_x(L,\theta)d\theta .
```

At the base state, the real part on the right-hand side equals $`2\pi bJ'_1(b)\ne0`$, which remains nonzero in a small neighborhood by continuity, and hence $`c=0`$. This step uses only the local background and the inner boundary, without assuming any boundary condition on the outer boundary.

### 1.4 Analyticity of the inner boundary

For a fixed regular background $`v`$ that extends regularly to a larger ball, define $`v_\alpha(X)=e^{i\alpha}v(e^{-i\alpha}X)`$. It is real analytic in $`\mathcal V`$ for small real $`\alpha`$, as follows from uniform real-analytic derivative bounds on the compact inner ball. Rotational covariance and uniqueness of the small solution yield

```math
\mathcal G(v_\alpha)(\xi)=\mathcal G(v)(\xi-i\alpha).
```

where shifting the argument preserves the normalization $`g_0\in\mathbb R`$ and rotation leaves the norm on the small ball unchanged. By the real analyticity of the left-hand side, the $`j`$-th derivative of the translated curve at zero satisfies a norm bound $`C j! r^{-j}`$ for some $`r>0`$. Differentiating mode by mode gives $`(-in)^j g_n`$, so that $`\|(|n|^j g_n)_n\|_{\mathcal X}\le C j!r^{-j}`$. For $`0<\epsilon<r`$, multiplying by $`\epsilon^j/j!`$ and summing over the order yields an additional weight $`e^{\epsilon|n|}`$. Consequently, the inner endpoint is also a real-analytic regular curve. Here we fix only the final effective background, without requiring the rotated background to solve the same small-disk feedback equation. The rotation is used solely to verify the regularity of the fixed background and requires no additional observations.

## 2 Synthesizing the local field with finitely many small disks

Choose $`M>1`$, first fixing $`M`$ and then taking the integer $`N`$ sufficiently large. Constants for balls of fixed radius may depend on $`A`$, and never depend on $`N`$. Write $`e(\theta)=(\cos\theta,\sin\theta)`$, and set

```math
R=N/5,\quad \theta_j=2\pi j/N,\quad e_j=e(\theta_j),
\quad y_j=R e_j,\quad 0\le j<N ,
```

```math
h_j=2+\cos(\theta_j-R\cos\theta_j),\qquad
\rho_j=\exp[-\pi N/(2M\sqrt R\,h_j)],\qquad
\rho=\max_j\rho_j\le \exp(-c\sqrt N/M). \tag{6}
```

where $`1\le h_j\le3`$ and the minimum distance between centers tends to $`2\pi/5`$. Setting $`B_N=\bigsqcup_j B_{\rho_j}(y_j)`$, for large $`N`$ we have $`\rho<1/4`$, and the closed disks are pairwise disjoint and all lie outside $`\overline B_{5A}`$.

### 2.1 Interaction matrix

Let $`\mathbf A_N`$ denote the matrix with zero diagonal and off-diagonal entries $`H_0(|y_j-y_l|)`$. Then

```math
\|\mathbf A_N\|_{\ell^2\to\ell^2}\le C N^{1/3}. \tag{7}
```

Since it is circulant, its norm is the maximum modulus of the quantities

```math
\sum_{l=1}^{N-1} H_0(d_l)e^{-2\pi i m l/N},\qquad d_l=2R\sin(\pi l/N).
```

Take the first half of the circle, while the second half follows similarly by $`l\mapsto N-l`$. Here $`d_l\asymp l`$, and the [Hankel asymptotics](https://dlmf.nist.gov/10.17.E5) give $`H_0(d)=\gamma e^{id}/\sqrt d+O(d^{-3/2})`$ with $`\gamma=\sqrt{2/\pi}e^{-i\pi/4}`$. The sum of the remainders is bounded. For $`l\le N^{2/3}`$, summing absolute values yields $`O(N^{1/3})`$. The remaining indices are partitioned into dyadic blocks $`P\le l<2P,\ l\le N/2`$. The forward difference of the phase $`\varphi_l=d_l-2\pi m l/N`$ is monotone with bounded total variation, and the modulus of the second forward difference is $`4d_{l+1}\sin^2(\pi/(2N))\asymp P/N^2`$. Set $`\eta=\sqrt P/N`$. The number of terms whose forward difference has distance from $`2\pi\mathbb Z`$ at most $`\eta`$ is at most $`C(1+\eta N^2/P)`$. The remaining terms are partitioned into a bounded number of subintervals, on which we apply summation by parts via

```math
e^{i\varphi_l}=(e^{i\varphi_{l+1}}-e^{i\varphi_l})/(e^{i(\varphi_{l+1}-\varphi_l)}-1)
.
```

The supremum norm and total variation of the reciprocal denominator are $`O(1/\eta)`$, because its real part is constant and its imaginary part is monotone on each subinterval. The unweighted sum over any subinterval is $`O(N/\sqrt P)`$. A further summation by parts against the monotone amplitude $`d_l^{-1/2}`$ yields $`O(N/P)`$. Summing over the dyadic blocks gives (7), with a constant uniform in the Fourier mode $`m`$.

### 2.2 Exact boundary equations including all angular Fourier modes

On the $`j`$-th circle we write $`Y_j(t)=y_j+\rho_j e^{it}`$. Given $`f`$ on each $`B_{1/4}(y_j)`$, set $`D_f=\max_j\|f\|_{C^1(\overline{B_{1/4}(y_j)})}`$. We seek the scattering correction in the form

```math
W_N[f](X)=\sum_j\int H_0(|X-Y_j(t)|)\mu_j(t)\,\frac{dt}{2\pi},
\qquad (\mathsf S\mu)_j=W_N[f](Y_j(\cdot))=-f(Y_j(\cdot)). \tag{8}
```

Let $`\mathbf b`$ be the angular mean and $`\boldsymbol\sigma`$ the residual density. Vector norms are taken in $`\ell^2_N`$ with norm $`(N^{-1}\sum_j |b_j|^2)^{1/2}`$ for scalar entries and the analogous norm for vector entries. The operator $`\mathsf S`$ maps $`\ell^2_N(L^2)`$ to $`\ell^2_N(H^1)`$. Let $`\mathsf P`$ be the angular-mean projection and $`\mathsf Q=I-\mathsf P`$, so that

```math
\mathsf S=\mathsf D+\mathbf A_N\mathsf P+\mathsf E,\qquad
\|\mathsf E\|\le C N\rho .
```

where $`\mathsf D`$ is the exact self-interaction of each disk. The inter-disk kernels have bounded values and first derivatives at points separated by a uniform positive lower bound, and the error in replacing the kernel by its center value, together with its derivative with respect to the observation angle, is $`O(\rho)`$, so blockwise summation gives the stated bound. The self-interaction is a convolution and preserves both projections. By the [small-argument expansion of $`Y_0`$](https://dlmf.nist.gov/10.8.E2), $`H_0(t)=1+(2i/\pi)(\log(t/2)+\gamma_{\rm E})+O(t^2(1+|\log t|))`$ with remainder derivative $`O(t(1+|\log t|))`$. Substituting $`t=\rho_j|1-e^{iu}|`$ and subtracting the constant term and $`(2i/\pi)\log|1-e^{iu}|`$ leaves a residual kernel with $`H^1`$ norm $`O(\rho_j^2(1+|\log\rho_j|))`$, since $`u\log|u|\in L^2_{\rm loc}`$. The multiplier on the constant Fourier mode is

```math
d_j=-i N/(M\sqrt R\,h_j)+O(1),\qquad d_j^{-1}=iM\sqrt R\,h_j/N+O_M(N^{-1}).
```

The principal kernel multiplier on the mean-zero part is $`-i/(\pi |n|)`$ (obtained from $`\log|1-re^{iu}|`$ as $`r\uparrow1`$), which is an isomorphism from mean-zero $`L^2`$ to mean-zero $`H^1`$. Since the residual convolution is small, we obtain $`\mathsf D^{-1}\mathsf P=O_M(N^{-1/2})`$ and $`\mathsf D^{-1}\mathsf Q=O(1)`$.

From (7) we have $`\|\mathsf D^{-1}(\mathbf A_N\mathsf P+\mathsf E)\|
\le C_M N^{-1/6}+CN\rho<1/2`$. On the right-hand side, the difference between $`f(Y_j(\cdot))`$ and $`f(y_j)`$ in the $`H^1`$ norm is at most $`C\rho D_f`$, whence $`\|\mu\|\le C_M N^{-1/2}D_f`$. Projecting the equation onto the nonconstant Fourier modes and using the preconditioned leading-order estimate for the mean gives

```math
\|\boldsymbol\sigma\|\le C_M \sqrt N\,\rho D_f,\qquad
\left\|\mathbf b+iM\sqrt R\,(h_j f(y_j))_j/N\right\|
\le C_M N^{-2/3} D_f . \tag{9}
```

Since $`H_0\mu_j\,dt/(2\pi)=G[-2i\mu_j/(\pi\rho_j)]\,ds`$, rescaling to the physical single-layer density requires only $`\rho_j>0`$ for each disk. These are estimates for the infinite-dimensional boundary equations. Because the single-layer potential has a continuous trace and is outgoing, (8) provides the exact exterior correction for the disk array. No microdisk Fourier modes are truncated, and no multiple scattering is neglected.

**Trace normalization.** Fix a finite $`N`$. For density $`\mu_j`$ in (8), replacing angular probability measure and $`H_0`$ by arclength and $`iH_0/4`$ gives density $`-2i\mu_j/(\pi\rho_j)`$. Under radial approach to a circle, each nonconstant Fourier coefficient of the logarithmic kernel is $`O(1/|n|)`$ times the ratio of the smaller to the larger radius raised to $`|n|`$. For $`L^2`$ densities, dominated convergence in the weighted square sum gives an $`H^1`$ trace, hence continuous boundary values. The smoother remainder and interactions across positive distances admit direct limits. No uniform bound in $`N`$ on the arclength densities is required.

### 2.3 Focusing term

On the fixed ball $`\overline B_{5A}`$, each derivative offixed order with respect to the observation variable of the kernel in (8) is uniformly $`O(R^{-1/2})`$, so the operator norm from the density to $`C^j`$ on this ball is bounded by $`C_j N/\sqrt R`$. Set $`K_N f=W_N[f]|_{B_{4A}}`$. By (9),

```math
\|K_N f\|_{\mathcal V}\le C_M D_f .
```

Using $`H_0(|X-y_j|)=\gamma R^{-1/2}e^{iR}e^{-ie_j\cdot X}+O_A(R^{-3/2})`$, the additional error in replacing the disk boundary by its center is $`O_A(\rho/\sqrt R)`$. Consequently,

```math
K_N p=-i M\gamma e^{iR}\frac{1}{N}\sum_j
h_j e^{iR\cos\theta_j}e^{-ie_j\cdot X}+O_{M,A}(N^{-1/6}). \tag{10}
```

The angular weight expands as $`2e^{iR\cos\theta}+\tfrac12e^{i\theta}+\tfrac12e^{-i\theta}e^{2iR\cos\theta}`$. After multiplying the three periodic entire functions by $`e^{-ie(\theta)\cdot X}`$, we estimate their Fourier coefficients along $`\Im\theta=\pm1`$, finding that the difference between the discrete mean and the integral mean is uniformly $`O_A(e^{-N+2R\sinh 1}/(1-e^{-N}))`$ on the fixed ball. This quantity is exponentially small and generally nonzero. The integral means of the two rapidly oscillating terms are $`O_A(R^{-1/2})`$, as seen directly from their zero- and first-order Bessel representations in the real vector $`qR e_x-X`$ for $`q=1,2`$. By the [Jacobi–Anger expansion](https://dlmf.nist.gov/10.12), $`\int e^{i\theta} e^{-ie(\theta)\cdot X}d\theta/(2\pi)=-i v_0(X)`$. Setting $`\lambda=-M\gamma e^{iR}/2\ne0`$, we obtain

```math
v_{\rm free}=(p+K_Np)/\lambda,\qquad
\|v_{\rm free}-v_0\|_{\mathcal V}\le C_A/M+C_{M,A}N^{-1/6} . \tag{11}
```

where the two factors of $`-i`$ produce the minus sign. The background is generated passively from a single incident wave and scattering by the physical disks.

## 3 Exact feedback and physical solution

On the small shape ball of Section 1, define

```math
T_g v=K_N(s_g[v]|_{\cup_j B_{1/4}(y_j)}).
```

By (2) and (9), both the operator norm from $`\mathcal V`$ to itself and the norm of its first shape derivative are $`O_M(R^{-1/2})`$. Both the angular mean and the nonconstant angular Fourier modes are solved exactly here via (8). The operator $`T_g`$ is complex-linear in the background variable. The constants depend only on the chosen small ball and the fixed $`M`$, and the input near the microdisks uses only the central scattered field, without any need to extend $`v`$ to those disks. For sufficiently large $`N`$, set

```math
v(g)=(I-T_g)^{-1}v_{\rm free},\qquad g=\mathcal G(v(g)). \tag{12}
```

Within the implicit-function-theorem neighborhood, we first choose a closed shape ball, and then a background ball that $`\mathcal G`$ maps into the half-radius shape ball and on which its derivative has norm at most $`C_*`$. Denote the background radius by $`\delta`$. First fix $`M`$ sufficiently large so that the first term in (11) is less than $`\delta/4`$, and then choose a sufficiently large **finite** $`N`$ so that the remainder in (11) is less than $`\delta/4`$ while $`\tau=\sup_g\max(\|T_g\|,\|D_gT_g\|)<1/2`$ is small enough to satisfy

```math
2\tau(\|v_0\|_{\mathcal V}+\delta)<\delta/4,\qquad
4 C_*\tau(\|v_0\|_{\mathcal V}+\delta)<1/2.
```

The first inequality controls $`\|v(g)-v_{\rm free}\|`$, so the shape map sends the closed ball into itself. From $`D_g v=(I-T_g)^{-1}(D_gT_g)v`$ it follows that the Lipschitz constant of the shape map in (12) is less than $`1/2`$. The Banach fixed-point theorem then yields an exact solution $`g_*,v_*`$. The function $`v_*`$ is regular in $`B_{5A}`$, being a linear combination of the plane wave and single-layer potentials on the distant disks. Freezing this background and applying Section 1.4 shows that $`H=H_{g_*},O=O_{g_*}`$ are analytic domains meeting all requirements.

Set

```math
s_c=\lambda s_{g_*}[v_*],\qquad
W=W_N[p+s_c],\qquad U=p+s_c+W .
```

Using (12) and the complex linearity of $`W_N`$, we have on $`B_{4A}`$ that

```math
\lambda v_*=p+K_Np+\lambda K_Ns_{g_*}[v_*]=p+W .
```

For regular solutions, equality in $`L^2`$ implies pointwise equality. Hence $`U`$ vanishes identically on $`\partial H,\partial O`$. On the boundary of each microdisk, (8) directly gives $`U=0`$. In $`\mathbb R^2\setminus\overline{B_N\sqcup H}`$, $`U`$ solves the Helmholtz equation, and $`U-p=s_c+W`$ is a finite outgoing sum satisfying the Sommerfeld radiation condition. It is the unique total field for the first sound-soft obstacle, and its restriction to $`\mathbb R^2\setminus\overline{B_N\sqcup O}`$ is the unique total field for the second sound-soft obstacle. The two scattered fields agree pointwise in the common exterior, so their far-field patterns are identical. The two obstacles are strictly distinct, and their respective component closures are pairwise disjoint. The complement of finitely many positively separated closed Jordan domains is connected, as any polygonal path joining two exterior points can be rerouted around disjoint outer collars of the domains one by one, replacing the segment from first entry to last exit at each step. The inner and outer central domains have strictly different areas and cannot be identified by any rigid motion. Rescaling by $`x=QX/k_0`$ restores the prescribed wavenumber and incident direction. If $`S`$ denotes the normalized scattered field and we set $`r=|x|, R'=k_0r`$, then the physical outgoing remainder $`\sqrt{r}(\partial_r-ik_0)S(k_0 Q^T x)=
\sqrt{k_0}\sqrt{R'}(\partial_{R'}-i)S(R' Q^T x/r)`$ tends to zero uniformly. Neither the incident amplitude, the direction, nor the wavenumber of the physical problem has been altered.

## 4 Shell spectrum and normal-derivative matching

In the shell $`O\setminus\overline H`$, the physical solution for the smaller obstacle itself restricts to a Dirichlet eigenfunction, whose exterior normal derivative trace on $`\partial O`$ coincides with that of the solution for the larger obstacle, since the two functions agree outside that boundary. Its real and imaginary parts are linearly independent. Otherwise, a nontrivial real linear combination would vanish in the shell and hence, by unique continuation, throughout the connected exterior of the smaller obstacle. If $`a_0\Re U+b_0\Im U=0`$, we let $`X_1=0,\ X_2\to+\infty`$ and then $`X_1=\pi/2,\ X_2\to+\infty`$. In both limits the scattering corrections vanish, yielding $`a_0=0`$ from the first and $`b_0=0`$ from the second. Thus the spectral multiplicity of the shell is at least two. Let $`Q_{d_0}`$ denote the exterior normal derivative trace on the outer central boundary for the larger obstacle, and let $`Y`$ be the space of corresponding normal derivative traces on the outer boundary of Dirichlet eigenfunctions vanishing on all boundary components of the shell. Taking $`B=B_N,\ e=U_-|_{O\setminus\overline H}`$, our construction provides an explicit witness for $`Q_{d_0}\in Y`$. The normal derivative data of the interior shell eigenfunction match the true exterior field, a property stronger than the mere existence of an interior shell resonance.

## 5 Dependencies and scope

The foundational inputs are standard exterior Dirichlet outgoing uniqueness, the Green representation, elliptic regularity, and unique continuation. The trace and compact embedding properties on bounded Lipschitz domains needed on the fixed annulus also follow from cylindrical Fourier truncation, where the $`L^2`$ tail of high Fourier modes is uniformly controlled by the first angular derivative bound and finitely many modes form a bounded set in $`H^1`$ on a bounded interval. For each mode $`w_n`$ we apply $`|w_n(0)|^2\le T^{-1}\|w_n\|_2^2+2\|w_n\|_2\|w'_n\|_2`$, multiply by $`\langle n\rangle`$, and sum to obtain the $`H^{1/2}`$ trace, with the other endpoint treated similarly. All references for special properties of Bessel functions used in the main proof are cited where invoked. The Nicholson and modified Bessel integral representations are used only for positive real arguments and real integer orders, large-argument asymptotics of fixed order are used only for $`H_0`$ and the fixed orders arising from finitely many differentiations, and large-order asymptotics for fixed positive argument are used only in Sections 1.1 and 1.3. The simplicity of the positive zeros of $`J_1`$ follows from initial-value uniqueness for the second-order ODE.

Limits are used solely to select a single finite configuration. The microdisk radii remain strictly positive, and local regular modes are used only to construct the inverse map. The two obstacles coincide completely on every shared disk, while their central boundaries are disjoint. Consequently, this example leaves open the uniqueness question when shared components are disallowed or when the obstacle is required to be connected.
