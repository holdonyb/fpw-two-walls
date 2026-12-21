# Equal-radius Sparse Microdisks, Nonresonance of the Individual Components, and the Number of Obstacles with the Same Data

[中文](supplement.zh.md) · [PDF](supplement.en.pdf) · [TeX](tex/supplement.en.tex) · [Index / 目录](README.md)

**Mathematical Supplement** This note establishes strengthened results that build upon the main paper. These refinements lie outside the verification scope of the core Lean endpoints.

## 0 Scope of Results

We use the theorem of two nodal boundaries from Section 1 of the main paper PI525, the single-layer normalization in (8), and the final finite-parameter feedback argument. Here we rework the distant disk array construction to provide a single-parameter sequence indexed solely by the integer $`N`$, where all limits serve only to select a sufficiently large finite $`N`$.

1. All peripheral microdisks can be chosen with equal radius. Their mutual distances and their distances to the center both tend to infinity, the total perimeter and area of the shared peripheral full disks tend to zero, and the set intersection still contains the central solid core. Each resulting obstacle remains bounded.

2. Both solid cores and all disks can simultaneously be made free of interior Dirichlet resonances at the prescribed wavenumber. The shell between the two nodal boundaries has a Dirichlet eigenvalue of multiplicity exactly two, which occupies the second and third positions among the first three eigenvalues.

3. For this pair of sound-soft obstacles, only a single plane-wave direction produces an identical complex far-field pattern, whereas the difference far-field operator is injective on $`L^2`$ densities and has an exactly two-dimensional kernel on finite complex measures. This phenomenon is compatible with the failure of uniqueness for a fixed incident wave.

4. For a separate multiplicity result, fix the number of components $`m_0`$ of a prototype unit and, for each integer $`q\ge1`$, construct at least $`2^q`$ obstacles sharing the same far-field pattern at the same fixed wavenumber and incident direction, each having $`q m_0`$ components. The common far-field pattern may vary with $`q`$.

Everything below is written for $`k=1,d=e_x=(1,0)`$. The symbols $`a,b,L,T,A,\mathcal X,\mathcal V,v_0,\mathcal G,\gamma`$ follow the main paper PI525. The disk centers are $`y_j=R e(\theta_j)`$, where $`e(\theta)=(\cos\theta,\sin\theta)`$ and $`\theta_j=2\pi j/N`$. Throughout this supplement, $`h_j`$ denotes exclusively the disk array weights, while the boundary displacement in the shape derivative of the solid core is written as $`h(\theta)`$. Constants in Section 1 depend only on the fixed ball, the fixed small neighborhood of shapes, the fixed differentiation order, and the amplitude bounds in (15). Section 5 allows constants to depend additionally on the chosen polynomial and on $`M`$.

## 1 Explicit Sparse Scaling

We set

```math
R=N^{3/2},\qquad \beta=\sqrt R/N=N^{-1/4},\qquad M=N^{1/12},\qquad
\rho=\exp[-\pi/(6M\beta)]=\exp[-\pi N^{1/6}/6]. \tag{13}
```

where each slot may either be empty or hold a disk of radius $`\rho`$. Vector norms for all subsystems are normalized by the total number of slots $`N`$, with empty slots padded by zeros. Below we first prove oscillatory bounds for the full set of slots, from which any subset follows by orthogonal compression.

### 1.1 Two Oscillatory Sums

Consider a real phase on an integer interval of length at most $`P`$ whose first forward difference is monotone, with the modulus of the second forward difference lying between $`c\lambda`$ and $`C\lambda`$ for $`0<\lambda<1`$. The range of the first forward difference meets the $`\sqrt\lambda`$ neighborhoods of integer multiples of $`2\pi`$ at most $`O(1+P\lambda)`$ times, and each such neighborhood contains $`O(1+1/\sqrt\lambda)`$ terms. The remaining indices are partitioned into segments according to the adjacent gaps between neighborhoods into which the first forward difference falls, splitting the segment even when a single step jumps across an entire neighborhood. Performing the telescoping summation of PI525 Section 2.1 on each segment shows that both the supremum and the total variation of the reciprocal difference are $`O(1/\sqrt\lambda)`$. Consequently, the exponential sum over any subinterval is bounded by

```math
C'(P\sqrt\lambda+1/\sqrt\lambda). \tag{14}
```

and when a slowly varying amplitude is included, summation by parts multiplies this bound by the sum of the supremum and the total variation of the amplitude.

**Circulant matrix.** Let $`\mathbf A_N`$ have off-diagonal entries $`H_0(|y_j-y_l|)`$ and zero diagonal entries. On the half-circle $`1\le l\le N/2`$, the chord length satisfies $`s_l=2R\sin(\pi l/N)\asymp Rl/N`$. The absolute sum of the Hankel asymptotic remainder is $`O((N/R)^{3/2})`$. The absolute sum of the principal term for $`l\le\sqrt N`$ is $`O(\sqrt{N/R}\,N^{1/4})=O(1)`$. Partitioning the remaining indices into dyadic blocks $`l\asymp P\ge\sqrt N`$, the second forward difference of the principal phase $`s_l-2\pi m l/N`$ has modulus $`\asymp RP/N^3`$, independent of the Fourier mode index. By (14) and the monotonicity of the amplitude, each dyadic block is bounded by

```math
C\sqrt{\frac{N}{RP}}\left(P\sqrt{\frac{RP}{N^3}}+
\sqrt{\frac{N^3}{RP}}\right)
= C\left(\frac PN+\frac{\sqrt N}{P}\right).
```

and summing each of the two terms over the dyadic blocks yields a bounded total. By symmetry on the other half-circle, unitary diagonalization of the circulant matrix gives $`\|\mathbf A_N\|\le C`$. Near-grazing Fourier modes are included in this estimate.

**Fast discrete averages.** For $`q=1,2`$, we have

```math
\frac1N\sum_j e^{iqR\cos\theta_j}a(\theta_j,X)=O(N^{-1/4}) \tag{15}
```

provided only that $`a`$ and its first angular derivative are uniformly bounded on the fixed ball. Removing a block of slots of width $`2\sqrt N`$ around each of $`N/4,3N/4`$ contributes $`O(N^{-1/2})`$ in absolute value. Partitioning the remaining indices into dyadic blocks according to the distance $`\asymp P`$ to the nearest of the two centers, and treating the left and right sides separately, we have $`\Delta^2(qR\cos\theta_j)=-4qR\sin^2(\pi/N)\cos\theta_{j+1}`$, so that (14) still applies. The unnormalized sum over all blocks is at most $`C(\sqrt R+\sqrt{N^3/(R\sqrt N)})=O(N^{3/4})`$, which yields (15). This step makes no assumption that $`2R<N`$. The amplitudes used below consist of $`e^{-ie(\theta)\cdot X}`$ multiplied by a fixed trigonometric polynomial.

### 1.2 Equal-radius Site Selection

Set $`h_j=2+\cos(\theta_j-R\cos\theta_j)`$. Within the direct sum of the complex Hilbert space and the real line $`L^2(B_{4A})\oplus\mathbb R`$ equipped with the real inner product, define

```math
Z_j=(e^{iR\cos\theta_j}e^{-ie(\theta_j)\cdot X},1).
```

and choose $`\chi_j\in\{0,1\}`$ independently with probability $`h_j/3`$ of taking the value 1. Since

```math
\mathbb E\left\|\frac1N\sum_j(3\chi_j-h_j)Z_j\right\|^2
=\frac1{N^2}\sum_j h_j(3-h_j)\|Z_j\|^2
\le \frac{9(|B_{4A}|+1)}{4N}. \tag{16}
```

we may fix a site selection achieving this bound. Alternatively, one may deterministically add each of the two candidate increments to the current partial sum one term at a time and select the one with the smaller norm, choosing 0 in the event of a tie, which yields the same deterministic bound because the conditional expectation of the squared norm equals the previous squared norm plus the variance of the current term. Using (15) and the last coordinate shows that the number of retained slots is $`n_N=(2/3+O(N^{-1/4}))N`$. The distance between adjacent slots is $`2R\sin(\pi/N)\sim 2\pi\sqrt N`$, and the total perimeter of the peripheral disk array is at most $`2\pi N\rho\to0`$. Once chosen, the site selection remains fixed for all subsequent shapes.

### 1.3 Full Multiple Scattering Feedback and Second-Order Remainder

On the constant Fourier mode, the exact single-layer convolution equals $`-i/(3M\beta)+O(1)`$, with inverse $`3iM\beta+O((M\beta)^2)`$. The inverse on the zero-mean subspace is uniformly bounded, and the inter-disk multiple scattering error has norm at most $`CN\rho`$. Because $`\|\mathbf A_N\|`$ is bounded, the preconditioned perturbation is $`O(M\beta+N\rho)=O(N^{-1/6})`$ uniformly across all site selections. Re-estimating the projection equations (8)–(9) of PI525 without assuming uniformity in any constant carrying the subscript $`M`$, we find that for any input with bounded $`D_f`$ near the disks,

```math
\|\mu\|\le C M\beta D_f,\qquad
\|\mathbf b+3iM\beta(\chi_j f(y_j))_j\|
\le C(M\beta)^2D_f,\qquad
\|\boldsymbol\sigma\|\le C(\rho+N\rho M\beta)D_f . \tag{17}
```

where the last two bounds are read directly from the constant-mode equation and the zero-mean equation respectively, and every polynomial multiple of $`\rho`$ is smaller than any negative power. Since the operator norm to the central fixed ball is $`O(N/\sqrt R)=O(1/\beta)`$, we obtain $`\|K_N f\|_{\mathcal V}\le C M D_f`$. Set $`\lambda=-M\gamma e^{iR}/2`$. After dividing by $`\lambda`$, the constant-mode error is $`O(M\beta)`$, the errors from nonzero angular Fourier modes and center-point substitution are superpolynomially small, and the far-zone kernel expansion error is $`O(R^{-1})`$. By (16), the site-selection error is $`O(N^{-1/2})`$. Expanding the angular weight as in PI525 Section 2.3, bounding the fast terms via (15), and using the first-derivative bound to estimate the discrepancy between the non-oscillatory discrete mean and the integral by $`O_A(1/N)`$, we obtain

```math
K_N p/\lambda=v_0+O_{\mathcal V}(N^{-1/6}),\qquad
\sup_g(\|T_g\|+\|D_gT_g\|)\le C M R^{-1/2}=O(N^{-2/3}). \tag{18}
```

so that for every sufficiently large finite $`N`$, the strict ball contraction and physical gluing in PI525 Section 3 apply in full. Writing $`\epsilon=|\lambda|^{-1}\asymp N^{-1/12},\ \zeta_N=|\lambda|/\lambda`$, we arrive at

```math
v_*=v_0+\epsilon\zeta_N p+O_{\mathcal V}(\epsilon^2),
\quad
g_*=\epsilon\,(D\mathcal G)_{v_0}[\zeta_N p]+O_{\mathcal X}(\epsilon^2). \tag{19}
```

without requiring the phase to converge to a single limit.

## 2 Simultaneous Nonresonance of All Components of the Obstacles

### 2.1 Shifted Second-Mode Shape Derivative

For $`|\zeta|=1`$, set $`g=(D\mathcal G)_{v_0}[\zeta p]`$, $`h=\Re g(i\theta)`$, and $`l=\Re g(L+i\theta)`$. Here second-order refers to the Fourier mode $`2`$, while only a first-order shape derivative is taken. By the Jacobi–Anger expansion and PI525 (5), the Fourier mode of order $`n`$ of the output induced by the incident increment is

```math
\frac{\zeta i^{|n+1|}}{J'_1(b)}
(J_{|n+1|}(b)-R_{|n+1|} J_{|n+1|}(a)).
```

which vanishes for $`n=0,-2`$. The term for $`n=2`$ is nonzero because if it vanished, $`J_3`$ and $`H_3`$ would be linearly dependent at both endpoints, producing a nontrivial angular-order 3 circular wave on $`a<r<b`$ satisfying Dirichlet conditions at both endpoints. Since angular order 1 has $`J_1`$ as its first radial mode without interior zeros at eigenvalue 1, the radial Rayleigh quotient for angular order 3 is strictly larger by at least $`8/b^2`$, which makes this impossible. Consequently, $`h_0=l_0=0`$ and

```math
b l_2-C R_3 h_2=i\zeta(J_3(b)-R_3J_3(a))/J_1'(b),\qquad
l_2=R_1^2 h_2 . \tag{20}
```

so the moduli of the second Fourier modes of both boundary displacements have positive lower bounds independent of $`\zeta`$. This verification also rules out misinterpreting the construction as merely altering the background field on invariant concentric circles.

### 2.2 Two-Mode Repulsion on the Filled Domains

Take either $`r_0=a`$ or $`b`$. If infinitely many $`N`$ yielded a Dirichlet eigenvalue 1 on the corresponding solid fill domain, we could choose unit $`L^2`$ eigenfunctions and pass to a subsequence along which $`\zeta_N\to\zeta`$. Extending the boundary displacement radially into the fixed disk via a smooth cutoff, the pullback map converges to the identity in $`W^{1,\infty}`$, and the Dirichlet energy provides weak compactness in $`H^1_0`$ and strong compactness in $`L^2`$. The limit of the weak formulation is a nontrivial eigenfunction on the disk. We now verify directly that the limit function must take the form $`J_1(r)(c_+e^{i\theta}+c_-e^{-i\theta})`$.

For $`0<x\le2`$, the alternating series gives $`2J_1(x)/x\ge 1-x^2/8`$. Taking the first five terms of the series at 4 as an upper bound yields $`J_1(4)/2\le1-2+4/3-4/9+4/45=-1/45`$. Thus $`2<a<4`$. Since the first eigenvalue of the annulus in angular order 1 is 1, the sine trial function in Section 2.3 together with the positivity of the potential gives $`\pi<b-a\le4\pi/\sqrt{13}`$, whence $`5<b<8`$. At $`r=a,b`$ we have $`J_0(r)=J'_1(r)\ne0`$. Angular modes in the disk with $`n\ge r`$ are ruled out by the angular potential $`n^2/x^2>1`$. For the remaining modes, the Bessel recurrence relations at $`J_1(r)=0`$ with $`z=r^2`$ yield

```math
\begin{aligned}
J_2/J_0&=-1,& J_3/J_0&=-4/r,& J_4/J_0&=(z-24)/r^2,\\
J_5/J_0&=12(z-16)/r^3,&
J_6/J_0&=-(z^2-144z+1920)/r^4,&
J_7/J_0&=-24(z^2-80z+960)/r^5 .
\end{aligned}
```

where at $`a`$ only the first two relations are needed. At $`b`$, using $`25<z<64`$, both monic quadratics are negative at both endpoints. Therefore each of the two disks has exactly two independent eigenmodes at the threshold eigenvalue.

Applying the bilinear Green identity against the two fixed entire solutions $`\varphi_\pm=J_1(r)e^{\pm i\theta}`$ gives $`\int_{\partial D_N}\varphi_\pm\partial_\nu u_N\,ds=0`$. The pulled-back normal derivative density converges weakly in $`H^{-1/2}`$, as seen by testing against a fixed lift and noting that both the gradient and mass coefficients converge uniformly. By (19), the pulled-back boundary trace of $`\varphi_\pm/\epsilon`$ converges strongly in $`H^{1/2}`$ to $`r_0J'_1(r_0)f(\theta)e^{\pm i\theta}`$, where $`f=h`$ or $`l`$. The tangential displacement makes no contribution because $`J_1(r_0)=0`$. Passing to the limit yields

```math
\begin{pmatrix}f_{-2}&f_0\\ f_0&f_2\end{pmatrix}\binom{c_+}{c_-}=0 .
```

where ordering both the two test functions and the two columns with the positive sign before the negative sign gives the determinant $`+|f_2|^2>0`$, a contradiction. Thus neither solid fill domain has an interior resonance for sufficiently large parameters. Because each microdisk has first Dirichlet eigenvalue $`j_{0,1}^2/\rho^2>1`$, taking the direct sum over the finite disjoint union shows that both complete sound-soft obstacles are free of interior resonances. This property is a consequence of the construction and is never assumed a priori in the direct problem or in the counterexample proof.

One can also directly extract the splitting coefficients of the two eigenvalues of the solid fill near the threshold. Min-max comparison ensures that there are exactly two eigenvalues $`\Lambda_N=1+O(\epsilon)`$ near the threshold. Along a subsequence, let $`(1-\Lambda_N)/\epsilon\to d`$. The right-hand side of the bilinear Green identity remains the boundary pairing, whereas the left-hand side is replaced by $`(1-\Lambda_N)\int_{D_N}\varphi_\pm u_N`$. Direct differentiation of $`(r^2 J_1'^2+(r^2-1)J_1^2)/2`$ via Bessel's equation yields $`rJ_1^2`$. Dividing by $`\epsilon\pi r_0^2 J_1'(r_0)^2`$ and passing to the limit therefore gives

```math
d\begin{pmatrix}0&1\\1&0\end{pmatrix}c
=2\begin{pmatrix}f_{-2}&f_0\\f_0&f_2\end{pmatrix}c .
```

whence $`d=\pm2|f_2|`$. Because two orthonormal eigenfunction sequences remain orthogonal in the subsequential limit, they cannot select the same eigenspace line. Since $`|f_2|`$ is independent of the phase, the two eigenvalues ordered by magnitude are $`1\pm 2|f_2|\epsilon+o(\epsilon)`$. Prior to fixing the prototype unit, no claim is made that the spectral gap is uniform across all $`N`$.

### 2.3 Exact Multiplicity Two in the Enclosed Shell

On the unperturbed annulus, the radial transformation $`u\mapsto\sqrt r\,u`$ produces the one-dimensional potential $`(n^2-1/4)/r^2`$. The first eigenvalue in angular order 1 equals 1, the first eigenvalue in every higher angular order is strictly greater than 1, and the first eigenvalue in angular order 0 is strictly less than 1. Testing angular order 1 with a sine function gives $`\pi^2/(b-a)^2\ge1-3/(4a^2)`$. The bound $`a>2`$ follows immediately from the alternating power series for $`J_1`$. The second eigenvalue in angular order 0 is at least $`4\pi^2/(b-a)^2-1/(4a^2)>1`$, so the unperturbed annulus satisfies $`\lambda_2=\lambda_3=1`$ with strict spectral gaps on both sides. The map $`P_g`$ induces a $`C^1`$ small deformation of the shell whose pulled-back Rayleigh quotient has upper and lower bounds tending to 1, so by the min-max principle the first eigenvalue remains strictly below 1 and the fourth eigenvalue remains strictly above 1. The two linearly independent real modes from PI525 Section 4 then force the middle two eigenvalues to be identically 1. This argument requires only that the perturbation of the two nodal boundaries be sufficiently small, and it applies equally to the original scaling.

## 3 One Direction, Two Measures, and One Doubly Degenerate Shell

Fix any pair of sound-soft obstacles obtained in Section 2. For the smaller obstacle, denote the total field by $`U`$, the scattered field by $`s`$, the union of all true boundary components by $`\Gamma`$, and the normal derivative on the boundary by $`q`$. In this section alone, we extend the direct problem linearly to entire incident waves generated by a finite complex measure $`\mu`$ via

```math
{\cal H}\mu(X)=\int_{S^1} e^{i\omega\cdot X}\,d\mu(\omega).
```

and denote the difference between the far-field patterns of the two obstacles by $`{\cal R}\mu`$. This extension serves solely to analyze the fixed pair of obstacles and adds no extra measurements to the original inverse problem. If $`{\cal R}\mu=0`$, then by Rellich's lemma and connectedness of the exterior, the restriction of the total field of the smaller obstacle to the shell is a Dirichlet eigenfunction. This restriction map is injective on the kernel. Indeed, if the total field vanishes in the shell, unique continuation implies that it vanishes throughout the exterior of the smaller obstacle, making $`{\cal H}\mu`$ an entire regular outgoing solution and hence identically zero. On circles of sufficiently small positive radius, the circular Fourier coefficients equal $`i^n J_n(r)`$ times the Fourier coefficient of order $`n`$ of the measure. Since for each fixed order $`J_n`$ does not vanish identically, every Fourier coefficient of the measure vanishes, and the density of trigonometric polynomials gives $`\mu=0`$. By Section 2, it follows that $`\dim_{\mathbb C}\ker{\cal R}\le2`$.

Let $`dm=d\theta/(2\pi)`$, which is merely our normalization convention for angular averaging. Define

```math
\psi(\omega)=\frac i2\int_\Gamma e^{-i\omega\cdot Y}\overline{q(Y)}\,ds_Y,\qquad
\mu_*=\delta_{-e_x}+\psi\,dm . \tag{21}
```

Using $`s=-S_\Gamma q`$ and $`G-\overline G=iJ_0/2`$, we have

```math
\overline U={\cal H}\mu_*-S_\Gamma\overline q .
```

where the second term on the right-hand side is an outgoing wave, and the left-hand side vanishes on all shared microdisks as well as on both central nodal boundaries. Consequently, $`\mu_*`$ and $`\delta_{e_x}`$ both belong to the kernel, and since their atomic parts are supported at distinct directions, they are linearly independent. Under a consistent far-field pattern normalization, one may also verify directly that $`\psi(\omega)=2\overline{F_-(-\omega)}/\overline\gamma`$. If $`\psi=0`$, then $`\overline s`$ is simultaneously outgoing and incoming, so the two radiation conditions together with Rellich's lemma imply $`s=0`$, contradicting the homogeneous Dirichlet boundary condition for a unit-modulus incident wave. Thus

```math
\ker{\cal R}=\operatorname{span}_{\mathbb C}\{\delta_{e_x},\mu_*\},\qquad
\ker{\cal R}\cap L^2(dm)=\{0\}. \tag{22}
```

and the only unit-direction Dirac atom lying in the kernel is $`\delta_{e_x}`$, whereas the antipodal atom by itself does not lie in the kernel. If one further requires that $`e^{i\theta}\mu`$ also belong to the kernel, comparing the two atomic parts forces $`b(e^{i\theta}+1)\psi(\theta)=0`$ almost everywhere, where $`b`$ is the coefficient of $`\mu_*`$. Hence $`b=0`$. Multiplying by further angular factors does not shrink this one-dimensional line any further.

This incident direction is a simple zero of the far-field pattern difference as a function of the incident angle. Here we fix the geometry first and differentiate the incident boundary data on compact sets, rather than differentiating Dirac atoms in the total variation norm of measures. The angular derivative of the incident wave is $`iX_2p`$, and the exterior Dirichlet solutions for both obstacles depend boundedly and linearly on the boundary trace data. If the full-aperture far-field pattern difference for this differentiated input also vanished, the resulting total field for the smaller obstacle would coincide inside the shell with a linear combination of $`U,\overline U`$. By unique continuation to the entire exterior of the smaller obstacle, the right-hand side would remain bounded at infinity whereas the left-hand side grows unboundedly along $`X_1=0`$, a contradiction. This angular derivative is used solely to state this additional property, and the main construction never uses any derivative with respect to incident direction or frequency.

## 4 Arbitrarily Many Candidates in a Single Family and Equality in the Spectral Budget

### 4.1 Admitting Local Incident Perturbations of a Complete Unit

First fix the balls and constants in PI525 (12). Using (18), select a sufficiently large finite $`N_0`$ so that $`\|v_{\rm free}(p)-v_0\|_{\mathcal V}<\delta/2`$, the last two contraction inequalities in PI525 (12) hold strictly, and both the solid-fill nonresonance and the shell spectral gap of Section 2 are already in force. We refer to the central core together with the selected finite disk array collectively as a unit, and denote the number of components of either obstacle choice in the unit by $`m_0=1+n_{N_0}`$. Choose a fixed $`L_0`$ large enough that the $`1/4`$ neighborhoods of all disks as well as $`\overline B_{5A}`$ are compactly contained in $`B_{L_0/2}`$. Let $`{\cal V}_0`$ be the $`L^2`$ closed subspace of regular Helmholtz solutions on $`B_{L_0}`$. For any $`f`$ in this subspace close to $`p`$, replace the free term in PI525 (12) by

```math
(f|_{B_{4A}}+K_{N_0}f)/\lambda .
```

while keeping the return operator $`T_g`$ unchanged. Interior elliptic estimates yield $`D_f\le C_{L_0}\|f\|_{{\cal V}_0}`$, so the original contraction remains uniformly valid on a small closed ball around $`p`$. The resulting solution pair $`g(f),v_*(f)`$ is Lipschitz continuous on this ball, which follows from the uniform contraction factor being strictly less than one together with the bounded linear dependence on $`f`$. Each solution produces two real-analytic nodal boundaries. Denote the total outgoing scattered correction by $`s[f]`$, defined by

```math
s[f]=\lambda s_{g(f)}[v_*(f)]+
W_{N_0}[f+\lambda s_{g(f)}[v_*(f)]] .
```

which does not require extending $`f`$ to the whole plane. This field is outgoing outside the smaller obstacle of the unit, and $`f+s[f]`$ vanishes identically on all shared disk boundaries and on both candidate central nodal boundaries within the domain of definition of the input. For $`|X|\ge 2L_0`$ we have

```math
|s[f](X)|\le C|X|^{-1/2},\qquad
|s[f](X)-s[\widehat f](X)|\le
C |X|^{-1/2}\|f-\widehat f\|_{{\cal V}_0}. \tag{23}
```

where the first term in the decomposition is controlled by PI525 (1)–(2) and the shape derivative bounds, and the second term is controlled by the bounded density-solution operator of the fixed disk array together with far-field kernel estimates. Both terms satisfy the two estimates in (23), with constants that may depend on the fixed unit while remaining independent of the number of copies and their spacing.

### 4.2 Simultaneous Closure of All Multiple Scattering Returns

For an integer $`q\ge1`$, set $`c_i=iD e_y,\ 1\le i\le q,\ e_y=(0,1)`$, where $`i`$ is the integer index. Because the unit centers are arrayed perpendicular to the incident direction, the original plane wave in each local coordinate system equals $`p`$ without phase shift. On the product closed ball in $`{\cal V}_0^q`$ equipped with the maximum norm, we solve

```math
f_i(X)=p(X)+\sum_{j\ne i}s[f_j](X+c_i-c_j),\qquad X\in B_{L_0}. \tag{24}
```

taking $`D>4L_0`$. By (23) and $`\sum_{l=1}^q l^{-1/2}\le2\sqrt q`$, both the norm of the right-hand side minus $`p`$ and its Lipschitz constant are bounded by $`C'\sqrt{q/D}`$. Here one may take $`C'=8\sqrt{\pi/3}\,L_0 C`$ because each inter-unit distance occurs at most twice and $`|X+c_i-c_j|\ge3D|i-j|/4`$. Fixing $`q`$ first and then choosing a sufficiently large finite separation $`D`$ yields a unique fixed point. Consequently, the global field

```math
p(X)+\sum_j s[f_j](X-c_j)
```

vanishes simultaneously on all shared microdisks and on all $`2q`$ candidate central nodal boundaries. Choosing either the inner or the outer central nodal boundary independently in each unit produces the exact same outgoing far-field pattern. This family therefore contains at least $`2^q`$ distinct admissible sound-soft obstacles, each having $`qm_0`$ connected components. Shrinking the $`f`$ neighborhood if necessary preserves the nonresonance of every solid fill domain, since the fixed unit in Section 2 has a strict spectral gap and the Rayleigh quotients vary continuously under small $`C^1`$ deformations. Each shell continues to satisfy $`\lambda_1<1<\lambda_4`$, and the two real phases of the single global total field force $`\lambda_2=\lambda_3=1`$.

Let $`T`$ consist solely of the $`2^q`$ members constructed above. In the notation of PI521, $`X_T`$ is the open obstacle obtained by selecting the outer nodal boundary in every unit, since this maximal member belongs to the family and has a connected exterior. The intersection of the closures of all members equals the closed obstacle obtained by selecting the inner nodal boundary in every unit. Consequently, the difference region $`Y_T`$ is the disjoint union of exactly $`q`$ shells, and counting eigenvalues with multiplicity gives

```math
N_{\le1}(Y_T)=3q,\qquad
\log_2|T|=N_{\le1}(Y_T)/3. \tag{25}
```

which provides an example achieving equality in the spectral counting coefficient of PI521. We do not assert that no other obstacles outside these $`2^q`$ members can share this far-field pattern. The finiteness theorem of PI519 applies to each fixed scattering dataset, whereas the common far-field pattern in (24) is permitted to vary with $`q`$.

### 4.3 Scope of the Equality Case and Non-Nested Members

Equation (25) counts eigenvalues strictly on the true difference domain. The looser index $`P_T=N_{\le1}(X_T)-N_{\le1}(B_T)`$ in PI521 equals $`9q`$ in the present construction. Inside the unperturbed disk of radius $`b`$, angular order 0 contributes two dimensions to the spectrum below 1 because $`J'_0=-J_1`$ and the values of $`J_0`$ at $`0,a,b`$ have signs positive, negative, and positive in succession, giving one root in each of the two monotone intervals. The first root in angular order 1 contributes two dimensions. For angular orders $`n\ge2`$, the second radial eigenvalue is strictly greater than 1, which is the second radial eigenvalue of angular order 1. The recurrence relations in Section 2.2 yield $`J_2(b),J_3(b)<0,\ J_4(b)>0`$, and since the Bessel functions are positive near the origin and have simple positive zeros, angular orders 2 and 3 each have one root below the radius while angular order 4 has none, and higher angular orders are excluded by angular potential comparison. The unperturbed outer disk therefore has an eight-dimensional spectrum strictly below 1. After the two-mode splitting of the solid fill, each outer core acquires a nine-dimensional spectrum less than or equal to 1, which persists under the small multi-unit perturbation, while none of the shared microdisks has any spectrum less than or equal to 1.

For any two distinct members of the family, taking the larger of the two choices in each unit produces another member of the family whose exterior coincides with the common exterior of the two members and is therefore connected. Selecting any unit in which the two members differ and restricting the total field of a kernel measure from the member that chooses the inner boundary in that unit to the corresponding shell yields the same injectivity as in Section 3. Because all members share the same far-field pattern $`F`$ for the given incident direction, the function $`\psi`$ in (21) is also identical across the family. The conjugated total fields agree on the common exterior and thus produce the exact same kernel measure $`\mu_*`$. Consequently, every pair of distinct members has the exact same two-dimensional measure kernel (22) and exhibits a simple collision exclusively at the single prescribed incident direction. This argument does not require one of the two members to be contained in the other.

## 5 An Alternative Calibration with Unit Normalization Factor

This section does not require the nonresonance corollaries derived from (19). For any target $`v\in\mathcal V`$ and any prescribed positive error tolerance $`\delta`$, we first choose a fixed trigonometric polynomial $`D(\theta)`$ so that

```math
p(X)+\int D(\theta)e^{-ie(\theta)\cdot X}\,dm(\theta)
```

approximates $`v`$ in $`\mathcal V`$ within half the prescribed tolerance. Indeed, the angular Fourier projections of $`v-p`$ converge in $`L^2`$ on the ball, the radial ordinary differential equation together with regularity at the origin forces each angular Fourier mode to be a constant multiple of $`J_{|n|}`$, and the angular integral via the Jacobi–Anger expansion reproduces a nonzero multiple of that regular mode on each Fourier mode. In particular, for $`v=v_0`$ one may take $`D=i e^{i\theta}-\sum_{|n|\le m}e^{in(\theta-\pi)}`$ with $`m`$ sufficiently large.

Retaining $`R=N^{3/2},\ \beta=N^{-1/4}`$, we instead choose a fixed $`M>2\|D\|_\infty/|\gamma|`$ strictly greater than 1. Keeping $`\rho=\exp[-\pi/(6M\beta)]`$, we set

```math
c=i e^{-iR}/\gamma,\qquad
h_j=2+(2/M)\Re(cD(\theta_j)e^{-iR\cos\theta_j}).
```

so that $`h_j\in[1,3]`$, which still allows us to select a subset of equal-radius disks via (16). Expanding the product gives

```math
Mh_j e^{iR\cos\theta_j}=2M e^{iR\cos\theta_j}+
\overline{cD(\theta_j)} e^{2iR\cos\theta_j}+cD(\theta_j).
```

and the oscillatory bound (15) remains uniformly valid for amplitudes whose phase depends on $`N`$ without changing the norm. Since $`-i\gamma e^{iR}c=1`$, the errors following (17) tend to zero for fixed $`M`$. Thus the actual field $`p+K_Np`$ generated by the unit plane-wave incidence alone achieves the prescribed approximation error, while the central return operator and its shape derivative are $`O_M(R^{-1/2})`$. When the target is $`v_0`$, the same contraction argument applies directly with $`\lambda=1`$. This variant demonstrates that the normalization factor can be removed altogether, achieving the target local field without introducing any auxiliary external sources.

## 6 Verification Scope

Independent scripts have numerically checked the circulant spectrum and fast discrete averages in the sparse scaling regime, finite-dimensional analogs of the equal-radius rounding procedure, the angular integrals governing the eigenvalue splitting under boundary displacement, the signs in the conjugated layer-potential identities, and finite-dimensional diagnostics for the multi-unit interaction. These scripts do not substitute for the full-norm asymptotic estimates, nor do they provide a rigorous numerical certificate that a specific finite disk array already lies inside the small ball required by the stated classion mapping theorem. Section 1 relies only on the local theorem of two nodal boundaries and the direct scattering operators from PI525, and the corollaries in Sections 2 through 4 all build on that construction. The main counterexample in PI525 does not depend on any of the refinements proved here.
