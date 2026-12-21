# Finite ambiguity and one-sided uniqueness tests

[中文](notes.zh.md) · [PDF](notes.en.pdf) · [TeX](tex/notes.en.tex) · [Index / 目录](README.md)

How many obstacles can realize a given far-field pattern? When does the field of one reference obstacle rule out every competitor? The seven notes below use local equation numbers and notation. References such as PI519 point to the corresponding note in this volume. Our current is $`J=\operatorname{Im}(\overline U\nabla U)`$. Each sufficient condition retains its own hypotheses. The analytical proofs and interval checks here are separate from the core Lean result.

## PI519 · Finiteness of the Total Number of Candidates for a Fixed Single-Wave Far-Field Pattern

Fix a single pair $`k>0,d\in S^1`$ with identical full-aperture complex far-field patterns. Each sound-soft obstacle is a possibly empty union of finitely many bounded regular real-analytic Jordan domains with pairwise disjoint closures. Arbitrary intersection, tangency, enclosure, and shared boundary arcs are permitted among different candidates. No a priori upper bound on the number of connected components in the candidate family is assumed. Comparisons are made solely in the true exterior and on the real plane.

### 1 Conclusion

Let $`\mathcal D`$ be the family of all distinct admissible open sets realizing the given data. For any nonempty finite subfamily $`T`$, define

```math
K_T=\bigcup_{D\in T}\overline D,\quad
G_T=\operatorname{unb.comp.}(\mathbb R^2\setminus K_T),\quad
H_T=\mathbb R^2\setminus G_T,
```

and let $`B_T`$ be the union of those Jordan domains that are contained as complete components in every member of the subfamily, where components are identified strictly by equality as open sets. Write

```math
a_T=|H_T|-|B_T|,\qquad A=2\pi j_{0,1}^2/k^2.
```

If $`|T|\ge2`$, then

```math
\boxed{\quad A\lceil\log_2|T|\rceil<a_T,\qquad
|T|\le 2^{\lceil a_T/A\rceil-1}.\quad} \tag{1}
```

For a singleton, $`a_T=0`$. Hence $`|T|\le 2^{\lfloor a_T/A\rfloor}`$ always holds. In particular, the strict improvement of (1) is preserved at integer thresholds.

Fix a realized obstacle $`S\in\mathcal D`$ and choose $`\overline S\subset B_R(0)`$ such that $`|U_S-e^{ikd\cdot x}|<1/2`$ for $`|x|\ge R`$. Every $`\overline D`$ is contained in the open disk $`B_R(0)`$. Otherwise, the open outward ray from a point of maximum modulus would lie in the common unbounded exterior of $`D,S`$, where Rellich's lemma and unique continuation yield identical true total fields, and taking the limit to the endpoint would force $`U_S=0`$, a contradiction. Thus $`H_T\subset B_R(0)`$. Any finite subfamily shares the same upper bound

```math
|\mathcal D|\le 2^{\lceil\pi R^2/A\rceil-1}. \tag{2}
```

Here, the upper bound for the entire family follows from the uniform bound on all finite subfamilies, without needing to construct collars simultaneously for infinitely many obstacles or assuming a priori that the family is countable. The radius R may depend on the reference field. This result strengthens the component-bounded part of #70 without using its nodal-arc enumeration.

### 2 Every Connected Gap Consumes Strictly Positive Area

The union $`K_T`$ of finitely many closed obstacle components is a regular closed set. The fill $`H_T`$ consists of this union together with the bounded open components of its complement, so $`H_T=\overline{\operatorname{int} H_T}`$, and $`\partial H_T=\partial G_T`$ lies on the union of the true boundaries. These properties remain valid for the singleton consisting of the empty obstacle. If $`\varnothing\ne T'\subset T`$, then $`G_T\subset G_{T'}`$, $`H_{T'}\subset H_T`$, and $`B_{T'}\supset B_T`$. If the inclusion $`H_{T'}\subset H_T`$ is strict, regular closedness ensures that

```math
W=G_{T'}\cap\operatorname{int}H_T\ne\varnothing .
```

Fix any connected component $`\Omega`$ of W. Choose $`D'\in T'`$ and let $`u=U_{D'}`$ denote the common total field on $`G_{T'}`$. All members of each subfamily agree on their common unbounded exterior. For $`x\in\partial G_{T'}`$, the true boundary of at least one member passes through x, so the common field tends to zero as x is approached from within $`G_{T'}`$. Since $`\overline{G_{T'}}\subset\overline{E_{D'}}`$, the field $`U_{D'}`$ has a continuous boundary trace. Similarly, for $`x\in\partial G_T`$, approaching from within $`G_T`$ yields the same boundary value $`U_{D'}(x)=0`$. Because $`\partial\Omega\subset\partial G_{T'}\cup\partial G_T`$, u vanishes identically on $`\partial\Omega`$. No other fields from T are extended into $`\Omega`$ here.

The gradient of u is bounded on the bounded set $`\overline\Omega`$, which follows near the boundary from the regularity of the true obstacle boundaries. Integrating along the line segment from an interior point to a nearest boundary point gives $`|u(x)|\le C\operatorname{dist}(x,\partial\Omega)`$. Applying a linear cutoff in the distance function between $`\varepsilon,2\varepsilon`$, the gradient of the error remains bounded in the boundary strip while the area of the strip inside the open domain tends to zero. After interior mollification, both the real and imaginary parts belong to $`H^1_0(\Omega)`$, without requiring smoothness of the new shell. If the two parts were linearly dependent over the reals, unique continuation from $`\Omega`$ to $`E_{D'}`$ evaluated along two sequences of points tending to infinity in the direction d and separated by a quarter-period would yield a contradiction.

Consequently, the real multiplicity of $`k^2`$ is at least two. Choose a real nonzero solution v orthogonal to the positive first eigenmode of the connected domain. This function must change sign, and testing with $`v^+,v^-`$ shows that the Rayleigh quotient on each nodal open set is $`k^2`$. Since the positive and negative parts can be obtained as limits after truncating $`0<|v|\le\varepsilon`$, each belongs to the corresponding zero-trace space. The Faber–Krahn inequality implies that the area of each nodal set is at least $`\pi j_{0,1}^2/k^2`$. If equality held for the total area, each of the two nodal sets would coincide with a disk up to a set of measure zero, the two open disks would be disjoint, and the union of their closures would cover the open set $`\Omega`$ (otherwise a set of positive area would be omitted). Two closed disks can at most be externally tangent, so the interior of the union of their closures equals the disjoint union of the two open disks, which cannot contain a connected open set intersecting both disks. Therefore

```math
|\Omega|>A,\qquad |H_T\setminus H_{T'}|>A. \tag{3}
```

The latter inequality alone is insufficient, as the next step requires selecting the specific component $`\Omega`$ that lies inside a designated obstacle component.

### 3 Both Subfamilies in Every Split Undergo a Strict Reduction

If $`|T|>1`$, there exists a complete component that is not shared by all members. All such non-shared closed components are disjoint from $`\overline B_T`$ because each coexists as a disjoint component alongside the shared components within at least one member. Follow a path from infinity inside $`\mathbb R^2\setminus\overline B_T`$ to an interior point of some non-shared component. This exterior region is connected, and the path can be chosen to avoid all intersection points of distinct analytic boundaries, which form a finite set (#1361). The first point of contact with $`K_T`$ lies on the boundary of some non-shared component O. This point cannot lie in the interior of any other closed component and avoids all intersections of distinct boundaries. Within a sufficiently small disk, after identifying identical duplicates, O is the only component present, and the outer half-disk lies in $`G_T`$.

Partition the family into two nonempty subfamilies $`T_+,T_-`$ according to whether O is included as a complete component. The small disk described above avoids $`K_{T_-}`$ and intersects $`G_T`$, so the entire disk lies in $`G_{T_-}`$ and contains interior points of O. Thus $`H_{T_-}\subsetneq H_T`$, which by (3) yields $`a_{T_-}<a_T-A`$. Similarly, if $`H_{T_+}\subsetneq H_T`$, we also have $`a_{T_+}<a_T-A`$.

For the remaining case, assume $`H_{T_+}=H_T`$. In the finite subfamily $`T_+`$, all other closed components lie at a strictly positive distance from $`\overline O`$. Choose a connected outer collar around the entire boundary of O that avoids $`K_{T_+}`$ and meets $`G_T`$ at the exposed point, so that the entire outer collar lies in $`G_{T_+}=G_T`$. Thus $`\overline O`$ is isolated in $`H_T`$. Take an interior point of O within the small disk constructed earlier, and let $`\Omega`$ be the connected component of $`G_{T_-}\cap\operatorname{int}H_T`$ containing this point. It must be contained entirely within O. By (3), $`|O|\ge|\Omega|>A`$. Meanwhile, $`B_{T_+}`$ gains at least O compared to $`B_T`$, which again gives $`a_{T_+}<a_T-A`$. This step also allows members of $`T_-`$ to retain other obstacle components inside O.

Repeatedly bisect the family down to singletons. The height h of the tree is at least $`\lceil\log_2|T|\rceil`$, and A is strictly deducted at each step along the longest branch until the leaf remainder reaches zero. This establishes (1).

### 4 Verification and Boundary Cases

The preliminary script `check_pi519_g4_count.py` performs exact connectivity tests on integer-coordinate rectangles, annular enclosures hiding shared components, corner contacts, nested configurations, and random disjoint families, covering 4492 subfamilies and 109113 difference-set components. The retention-side shell remained unchanged 1986 times, in 62 of which the deletion side still left residual obstacles inside O. Replacing the minimum area per connected component with the minimum area of the total difference set failed to imply that O is sufficiently large in 23 instances. That invalid inference has been excluded. Rectangles are used solely to test the geometric logic and are not treated as examples with identical scattering data.

### 5　Addendum. One extra complex measurement after the first experiment

The following two corollaries develop the argument of this note. They lie outside the Lean verification of the main counterexample. Let $`T=\mathcal D`$ be the finite family realizing the first data set, with $`|T|\ge2`$ and incident direction $`d`$. Choose $`B_R`$ as in Section 1. Write $`N_R`$ for the number of Dirichlet eigenvalues of this disk at most $`k^2`$, counted with multiplicity.

**Claim.** Exclude $`d`$ and at most

```math
\binom{|T|}{2}(N_R-2)
```

other incident directions. For each remaining direction $`d'`$, there is a finite exceptional set of observation directions. For every $`\omega'`$ outside that set, the single complex number $`F_D(\omega';d',k)`$ distinguishes all members of $`T`$.

**Proof.** Fix two distinct members. The filled hull of at least one singleton is properly contained in the filled hull of the pair. Otherwise the two closures would agree and so would their interiors. For that side choose a connected open set $`\Omega`$ as in Section 2. It depends only on the geometry of the pair. For every incident direction at which the two full far fields agree, the total field on the chosen side restricts to a Dirichlet eigenfunction on $`\Omega`$.

Distinct directions give complex-linearly independent restrictions. A finite relation propagates by unique continuation to the entire exterior on the chosen side. The corresponding sum of plane waves would then be $`O(|x|^{-1/2})`$ at infinity. Yet for pairwise distinct $`d_j`$,

```math
\lim_{T_0\to\infty}\frac1{4T_0^2}
 \int_{[-T_0,T_0]^2}\left|\sum_j c_j e^{ikd_j\cdot x}\right|^2dx
 =\sum_j |c_j|^2 .
```

Every cross term has a nonzero frequency in at least one coordinate, so its mean tends to zero. Decay forces the left side to vanish. Thus every coefficient is zero.

There is also a strictly lower first eigenmode. Indeed, the two real phases at the original direction are independent, and the first eigenvalue of a connected domain is simple. Extension by zero to $`B_R`$ and the min-max principle now give at most $`N_R-1`$ collision directions for this pair, including $`d`$. Take the union over all pairs. For any remaining $`d'`$, each far-field difference is real analytic in the observation angle and does not vanish identically. Analyticity follows directly from the far-field integral over the compact boundary. Each difference has finitely many zeros. Another finite union proves the claim.

The exceptional sets can depend on the first data set. The proof gives no universal pair of prespecified incidences and assumes no efficient enumeration of candidates. The counterexample uses only the original experiment.

### 6　Addendum. A criterion using one reference obstacle

Let $`U_S`$ be the total field for a known obstacle $`S`$. Assume its normal derivative is nonzero at every boundary point and that the third Dirichlet eigenvalue of each component $`O`$ satisfies $`\lambda_3(O)>k^2`$, counting multiplicity. With competitors ranging over the original class,

```math
S\text{ is unique}
 \quad\Longleftrightarrow\quad
 E_S\cap\{U_S=0\}\text{ contains no regular real-analytic Jordan curve.}
```

Given such a curve, fill its interior, removing any components of $`S`$ it encloses and keeping all others. The curve has positive distance from $`\overline S`$. Restriction of the old field solves the new problem with the same far field for a different obstacle.

Conversely, let $`D`$ be another candidate. If it protrudes beyond $`S`$, it has an interior point in $`E_S`$. Approach this point from far away through the connected set $`E_S`$. The first contact with $`\overline D`$ exposes an open arc of its boundary, since the local exterior half-neighborhood of a regular wall is connected. Agreement of the two fields on the common unbounded exterior gives $`U_S=0`$ on this arc. Continue that identity along the analytic Jordan wall for as long as it stays in $`E_S`$. At any first contact with $`\partial S`$, take a real phase with nonzero normal derivative. The sound-soft field extends analytically across a regular analytic wall. By the implicit function theorem the only nearby zero arc of that phase is the wall itself, contradicting arrival from the exterior. The entire curve therefore stays in $`E_S`$ and is nodal.

In the absence of such an exterior curve, $`D\subset S`$. For a proper inclusion, regular openness gives a component $`O`$ with $`O\setminus\overline D`$ nonempty. Take any connected component of this difference. The cutoff and phase-independence arguments of Section 2 give a three-dimensional trial space with Rayleigh quotients at most $`k^2`$, spanned by the first mode and two modes at $`k^2`$. Extending by zero to $`O`$ contradicts the spectral assumption. The two extra hypotheses are used only for this criterion on the reference obstacle.

## PI520 · One-Sided Energy Flux, Full Cross Sections, and Spectral Exclusion

We use only a fixed incident wave $`e^{ikd\cdot x}`$, the physical branch, analytic true boundaries, and the exterior outgoing condition. Arbitrarily many components are allowed. Sections 1–4 establish implications valid for each reference obstacle, whereas the two unit disks in Section 5 serve solely to verify that these implications indeed accommodate backflow.

### 1 Zero Flux Across Full Cross Sections

Fix S and set $`E=\mathbb R^2\setminus\overline S,\ U=U_S,\ J=\operatorname{Im}(\bar U\nabla U)`$. If an obstacle D with the same far-field pattern is not contained in S, then $`D\setminus\overline S`$ is nonempty because S is regular open. Let G be the common unbounded exterior. Take any nonempty connected component $`\Omega`$ of $`E\setminus\overline G`$, which forms a complete pocket. By Section 2 of PI519 applied to $`T=\{S,D\},T'=\{S\}`$, the field U has vanishing trace on its boundary, its real and imaginary parts are linearly independent in $`H^1_0(\Omega)`$, and

```math
|\Omega|>A=2\pi j_{0,1}^2/k^2 .
```

Here all holes are retained, and one cannot arbitrarily excise a subchamber.

Choose a unit vector n with $`n\cdot d>0,\ b=k n\cdot d,\ t=x\cdot n,\ s=x\cdot n^\perp,\ j=n\cdot J`$. The cross-sectional subscript t denotes the intersection of the entire line with a set, equipped with the measure $`ds`$. Extend $`\mathbf 1_\Omega J`$ by zero. This extension is compactly supported, belongs to L¹, and is distributionally divergence-free. Indeed, testing the weak equations for the two real solutions against a test function multiplied by the other solution and subtracting yields zero divergence. Using a test function that depends only on t and cutting it off outside the support, the vanishing distributional derivative of

```math
\int_{\Omega_t} j(t,s)\,ds=0. \tag{1}
```

implies that it is constant almost everywhere, compact support forces this constant to be zero, and continuity after extension yields the equality for every t. The individual segments on either side of a hole need not integrate to zero separately. The script uses a divergence-free field on an annulus to verify that the fluxes across the left and right segments are $`\pm 9/2`$.

### 2 One-Sided Upper Bounds

Take any $`\lambda>1/b`$ and set

```math
L_n(t)=\inf_{\lambda>1/b}\int_{E_t}(1-\lambda j)_+\,ds. \tag{2}
```

The outgoing asymptotics yield $`j=b+O(|x|^{-1/2})`$ uniformly. For any compact parameter interval contained in $`(1/b,\infty)`$, the positive part can be nonzero in E only within a fixed bounded region. Because the integral for each t is continuous in the parameter, one may take the infimum over a countable dense subset, so that L is measurable and dominated by the bounded, compactly supported cross-sectional function associated with any fixed trial parameter. By (1),

```math
\sum_{\Omega}|\Omega_t|\le L_n(t),\qquad
\#\{\Omega\}\,A<\int_{\mathbb R}L_n(t)\,dt \tag{3}
```

whenever at least one pocket exists. It suffices to sum over finitely many **mutually disjoint** pockets first, as overlapping pockets from different candidates cannot be counted repeatedly. This conclusion also applies to complete pockets formed by the common shell of the same reference obstacle S and an entire finite family of obstacles sharing the same far-field pattern. If the right-hand side is $`\le A`$, then every obstacle D with the same far-field pattern satisfies $`D\subseteq S`$. One is permitted to choose any measurable piecewise trial parameter in t to obtain an upper estimate. Truncating to a finite observation box for optimization generally underestimates the continuous global budget.

There is also a separation method that avoids integrating over the entire area. If all pockets are known to lie within a bounded box, it suffices to integrate only inside the box. If $`j>0`$ in E along some cross-sectional line within the box, then by (1) and the openness of the cross section, the pocket is empty along this line. Connectivity forces each pocket to lie within an open strip bounded by separating lines, and one may apply (3) or the spectral bound of the next section to each strip individually. If positivity is known only almost everywhere, one must also verify the cross-sectional conclusion on each separating line actually used.

### 3 Exclusion at the Spectral Threshold Equality

For any measurable cross-sectional upper bound L (such as (2) or an in-strip upper bound after separation), set

```math
\mathcal D_L=\{f\in H^1(\mathbb R):f=0\text{ a.e. on }\{L=0\},
\ \int_{L>0}|f|^2/L^2<\infty\}.
```

Let $`\lambda[L]`$ be the infimum of $`\int(|f'|^2+\pi^2|f|^2/L^2)/\int |f|^2`$ over nonzero f, where the potential energy in the region of vanishing denominator is integrated according to the definition above. If no nonzero f exists, take $`+\infty`$. When L is used only on a given open strip, set it to zero outside the strip.

Extend U by zero outside the pocket and denote the result by W. Set $`N(t)=\|W(t,\cdot)\|_2`$. The norm inequality for Hilbert-space-valued Sobolev functions yields $`N\in H^1`$ and $`|N'|\le\|W_t\|_2`$. Approximating by $`C_c^\infty(\Omega)`$ and extracting a subsequence shows that almost every slice lies in $`H^1_0(\Omega_t)`$. Applying a one-dimensional Dirichlet comparison segment by segment, where each segment length is at most the sum of the cross-sectional lengths, we obtain

```math
\int |N'|^2+\pi^2\int_{L>0} N^2/L^2
\ \le\ \int_\Omega|\nabla U|^2=k^2\int N^2 . \tag{4}
```

In fact, the first inequality is strict. If equality holds, both nonnegative differences vanish. On a positive open interval I of the continuous function N, equality in the real Hilbert inner product gives $`W_t=(N'/N)W`$ almost everywhere. Consequently $`W(t,\cdot)=N(t)g`$, where g is a unit vector independent of t. Next, choose a regular cross section within this interval on which equality holds. Equality in the transverse Poincaré inequality requires a single interval of length exactly L, equal to the total length of that cross section, with g given by the first sine Fourier mode on that interval multiplied by a single complex constant and vanishing elsewhere. Thus U has collinear real and imaginary parts on the nonempty open set $`\Omega\cap\{t\in I\}`$, and unique continuation to E contradicts the fixed incident wave. Therefore

```math
\lambda[L]\ge k^2\quad\Longrightarrow\quad
\text{no pocket in this strip}. \tag{5}
```

If every open interval on which L is positive almost everywhere has length at most $`\pi/k`$, applying the longitudinal Poincaré inequality to each component of $`\{N>0\}`$ suffices for exclusion. In particular, a single strip of width $`\le\pi/k`$ is directly excluded. If n is unnormalized, t must be rescaled to represent distance, which multiplies the derivative term in the original t coordinate by $`|n|^2`$, multiplies the area integral by $`1/|n|`$, and sets the upper bound on the strip width to $`\pi|n|/k`$.

### 4 From One-Sided Inclusion to Uniqueness

If any of the certificates above forces every obstacle with the same far-field pattern to satisfy $`D\subseteq S`$, then $`G_{\{S,D\}}=E`$. If $`D\ne S`$, exchanging the reference roles and applying Section 2 of PI519 yields a nonempty $`\Omega\subset S_j`$ as a component of $`S\setminus\overline D`$ with area $`>A`$ and at least three Dirichlet eigenvalues $`\le k^2`$ counted with multiplicity. Hence, if every $`S_j`$ satisfies $`|S_j|\le A`$ or $`N_{\le k^2}(S_j)\le2`$, uniqueness is guaranteed. These conditions may be chosen independently for each component, and the latter condition encompasses $`\lambda_2(S_j)>k^2`$. If two obstacles under comparison both pass the one-sided inclusion criterion, mutual inclusion also directly yields uniqueness. No assumptions are imposed here on the spectrum, size, number of components, or zero-flux strip geometry of the competing obstacle.

### 5 Independent Verification

The script `check_pi520_g4_flux.py` uses an overdetermined boundary collocation method with distinct phases, cross-checks analytic derivatives against finite differences, employs independent linear programming to verify cross-sectional ordering, and retains the restriction at the endpoint $`\lambda\downarrow 1/b`$. Take $`k=1,d=(1,0)`$ and two open unit disks centered at $`(0,\pm11/5)`$. Truncation orders 18 and 24 with grid spacing 0.06 and half-width 15 both yield $`j_{\min}\simeq-0.68335936`$, with an in-box budget of 17.505364. A staggered grid with spacing 0.03 gives 17.518800, while a half-width of 24 with step size 0.05 gives 17.509822. All of these serve purely as diagnostics.

The companion PI520 interval appendix and `check_pi520_g4_flux_cert.py` use all-order tail bounds and interval arithmetic to prove that this same example strictly passes the stripwise certificate while exhibiting negative flux. What is obtained is a uniqueness certificate for a single reference obstacle against an arbitrary competing obstacle. Its numerical estimates do not enter the general proofs in Sections 1–4.

## PI520 · Rigorous Enclosure for the Two-Disk Backflow Example

This appendix verifies only $`k=1,d=(1,0)`$, $`S=B_1((0,11/5))\cup B_1((0,-11/5))`$. The competitor remains an arbitrary finite union in the admissible class. We use `check_pi520_g4_flux_cert.py` with Python 3.11.2, python-flint 0.9.0, and single-threaded 144-bit Arb/Acb arithmetic. Floating-point numbers are used solely to display elapsed time and two intermediate upper bounds, while all assertions use balls or integers. In this example we prove $`F_D=F_S\Rightarrow D=S`$ and $`J_x(-18/5,0)<-0.68`$. This constitutes an independent second solve alongside standard grid computations.

### 1 All-Order Radial Bounds

Write $`H_n=H_n^{(1)},\ D_n=2^{n-1}(n-1)!`$ ($`n\ge1`$). A conservative upper bound valid in the entire exterior domain is

```math
|H_n(r)|\le h_n(r)=\sqrt{2/(\pi r)}\exp(|n^2-1/4|/r).
```

Indeed, $`\sqrt r H_n`$ satisfies $`v''+v=(n^2-1/4)v/r^2`$. Applying backward variation of constants to this equation from the outgoing leading term at infinity, where the real-axis sine kernel is at most one, yields this bound via Volterra iteration. Negative orders follow from $`H_{-n}=(-1)^n H_n`$. The script verifies $`h_0(1),h_1(1)<2`$, $`h_0(12/5),h_1(12/5)<1`$, $`|H_1(1)|>|H_0(1)|>7/10`$, $`|H_2(1)|>8/5`$.

By $`H_{n+1}=2nH_n/r-H_{n-1}`$, induction at 1 shows that $`|H_{n+1}/H_n|\ge n`$ holds for $`n\ge1`$. Thus from the second order onward, the multiplier for the normalized lower bound is at least $`1-1/(2n(n-1))`$, and the product of these multipliers is at least $`1-1/2`$, giving $`|H_n(1)|>(2/5)D_n`$. For $`r\ge1`$, $`|H_n(r)|/D_n`$ is at most 3 in the first two orders and accumulates an amplification of at most $`\exp(\sum_{n\ge2}1/(4n(n-1)))`$ thereafter, so it is at most 4. For $`r\ge12/5`$, we instead estimate $`2^n|H_n(r)|/D_n`$, which is at most 4 in the first two orders with subsequent recurrence coefficients $`2/r,1/(n(n-1))`$, and is therefore at most $`4e<12`$. Consequently,

```math
\sup_{r\ge12/5}|H_j(r)/H_j(1)|
\le\min(20,40\,2^{-|j|}) .
```

For the normalized outgoing basis $`r\ge1`$ on $`\mathcal H_j=H_j(r)e^{ij\theta}/H_j(1)`$, the first-derivative formula in terms of adjacent orders yields $`|\mathcal H_j|,|\partial_x\mathcal H_j|\le11(1+|j|)`$, while for the low orders 0 and 1 the raw bounds above suffice.

### 2 Verifying the Infinite Tail of the Fourier System

Reflection across the x-axis preserves the incident wave and the two disks. Denote the normalized coefficients of the upper disk by $`b_j`$ and those of the lower disk by $`b_{-j}`$. The boundary equation for the upper disk is

```math
(I+T)b=g,\quad g_n=-i^nJ_n(1),\quad
T_{nj}=\frac{J_n(1)H_{-j-n}(22/5)i^{-j-n}}{H_{-j}(1)} .
```

This translation formula can also be checked directly from the regular expansion. About the upper center, expand the unnormalized wave of order $`(-j)`$ centered at the lower disk as a $`J_n(r)e^{in\theta}`$ series. For $`n\ge0`$, applying $`(\partial_x-i\partial_y)^n`$ at the center extracts the n-th coefficient, while for negative orders one uses $`(-\partial_x-i\partial_y)^{-n}`$, and the adjacent-order formula provides the stated factor. The inter-center direction is $`+i`$. This involves the same fixed incident wave rather than a multi-incidence fit.

Take the $`\ell^1`$ weight $`w_n=1+|n|`$. The ratio of Fourier mode coefficients for a regular field from radius 2 to 1 is at most $`5\,2^{-|n|}`$, which follows from the alternating Bessel series bounds $`|J_n(1)|\le2^{-n}/n!,\ J_n(2)\ge(1-1/(n+1))/n!`$ for $`n\ge1`$ together with $`J_0(2)>1/5`$ from the script. On the circle of radius 2, the distance to the other center is at least $`12/5`$. Therefore

```math
|T_{nj}|\le5\,2^{-|n|}\min(20,40\,2^{-|j|}).
```

Set $`P=48`$, let $`|n|,|j|\le P`$ be the operator T retaining only $`T_P`$, and keep the identity operator on the remaining orders. Writing $`d_P=2(P+3)2^{-P}`$, we obtain from $`\sum w_n2^{-|n|}=7`$ the bounds

```math
\|g-g_P\|\le d_P,\quad
\|T-T_P\|\le\epsilon=100d_P+1400/(2^{P+1}(P+2)).
```

Ball inversion of the finite 97-by-97 matrix verifies $`\|(I+T_P)^{-1}\|<40`$, and the norm of $`b^P=(I+T_P)^{-1}g_P`$ is less than 8. Since $`40\epsilon<1`$, we have

```math
\|b-b^P\|\le40(d_P+\epsilon\|b^P\|)/(1-40\epsilon)<6\cdot10^{-9}.
```

The solution to this infinite system indeed constructs the physical field. The radial bounds provide convergence on the boundary and to first order, while the row decay above yields higher-order convergence. The outgoing property is obtained by taking the limit of the exterior Green representation for the finite sums on any enclosing circle, followed by exterior Dirichlet uniqueness. Discarding $`18<|j|\le48`$ leaves a weighted norm smaller than $`5.34\cdot10^{-12}`$. The total truncation errors from the two disks for U and $`U_x`$ are each at most e, where e is 22 times the sum of the two error terms in the script, satisfying $`e<2\cdot10^{-7}`$.

### 3 Infinity and Interval Covering

Set $`a_j=b^P_j/H_j(1),\ |j|\le18`$. At points whose distance to both centers is at least 24, we have

```math
|U-e^{ix}|\le 2\sum |a_j| h_j(24)+e < 0.962 .
```

If a collar D with the same far-field pattern extended outside the rectangle $`(-24,24)\times(-27,27)`$, we could take a point maximizing the corresponding directed coordinate and compare along the outward ray in that coordinate, which in the limit forces $`U=0`$, a contradiction. Hence all pockets lie inside the rectangle. Here we compute flux only within the certified rectangle, without treating the finite observation box as the whole plane.

For each rectangle to be covered, take its center and half-widths $`u,v`$ with $`\delta^2=u^2+v^2`$. If the distance from the center to either disk center minus $`\delta`$ is not certified to be at least 1, we subdivide further. Otherwise, we estimate the radial bounds at the lower grid endpoint of this difference, starting from $`h_0,h_1`$ and using the absolute-value three-term recurrence to obtain $`B_n`$. For any l-th directional derivative of the truncated field along a unit vector, as well as mixed derivatives given by l unit vectors, we take

```math
M_l=1+\sum_{\rm disks}\sum_{j=-18}^{18}|a_j|\,2^{-l}
\sum_{i=0}^l\binom{l}{i}B_{|j+l-2i|}.
```

This comes from decomposing each real directional derivative into two raising and lowering derivatives with coefficients of modulus $`1/2`$. The lower disk is handled by y-reflection. Let $`j^P`$ be the flow component computed from this 18-th order field, whose truncation error is at most $`e(M_0+M_1+e)`$. The script uses ball arithmetic to directly evaluate $`j^P,\partial_xj^P,\partial_yj^P`$ at the center. Along any unit direction, the absolute value of its second derivative is at most $`3M_1M_2+M_0M_3`$. Thus a lower bound is given by the lower endpoint of the ball

```math
\underline j=j^P-u|\partial_xj^P|-v|\partial_y j^P|
-\delta^2(3M_1M_2+M_0M_3)/2-e(M_0+M_1+e)
.
```

Along segments we take $`u=0`$ and again use y-reflection symmetry. The negative-flow test uses the upper endpoint of the center ball to obtain $`J_x(-18/5,0)<-0.68`$.

### 4 Rigorous Exclusion

Between the two side endpoints $`-24,24`$, insert the vertical lines

```math
-21,-18,-15,-12,-9,-6,-1.5,1.5,4.5,5.5,8.5,11.5,14.5,17.5,20.5,23.5 .
```

All of these lines are disjoint from the two disks. The script adaptively bisects $`0\le y\le27`$ and verifies $`\underline j>0`$ on all 1765 final subsegments. Thus by PI520 (1), no complete pocket can cross any of the vertical lines above. Except for $`-6<x<-1.5`$, every strip has width at most $`3<\pi`$, which is ruled out by the vertical Poincaré inequality.

On the remaining strip we choose $`\lambda=2`$ and subdivide the upper half-rectangle, counting zero if $`\underline j>1/2`$ and otherwise subdividing until both half-widths satisfy $`\le 1/16`$, at which point $`8uv(1-2\underline j)`$ is added to the total area upper bound for the upper and lower halves combined. Accumulating 4607 leaf rectangles yields

```math
|\Omega|\le\int_{-6}^{-1.5}\int_{-27}^{27}(1-2j)_+\,dy\,dx
\le 31.706292 <31.71<2\pi(12/5)^2<A.
```

Finally, a ball check of $`J_0(12/5)>0`$ together with $`0<r\le12/5`$ on $`J_1(r)>0`$ (from the first two terms of the alternating series) gives $`j_{0,1}>12/5`$. The remaining strip is therefore also impossible. Hence $`D\subseteq S`$. Since each component has area $`\pi<A`$, PI520 §4 yields $`D=S`$.

This example verifies only that the one-sided criterion has a nonempty range of applicability. General components do not possess these numerical upper bounds specific to the two-disk configuration.

## PI521 · Spectral bounds for candidates with identical data

The following tightens the spectral counting of PI519 componentwise. We still use the physical field for fixed $`k`$ and $`d`$, with any finite union of admissible obstacles, allowing the empty obstacle. For a bounded open set $`X`$, let $`N(X)=N_{\le k^2}(-\Delta_{X,D})`$, counted with multiplicity, and $`N(\varnothing)=0`$. For non-smooth open sets we use the Dirichlet realization on $`H^1_0(X)`$. Extension by zero to a large disk yields a compact embedding and a finite low-lying spectrum. We retain the notation $`T,H_T,B_T,A`$ from PI519.

### 1 Two Counting Differences

Let

```math
X_T=\operatorname{int}H_T,\quad P_T=N(X_T)-N(B_T),\qquad
I_T=\bigcap_{D\in T}\overline D,\qquad Y_T=X_T\setminus I_T.
```

Here $`I_T`$ allows regions where the various candidates only partially overlap. For a non-empty subfamily $`T'\subset T`$, we have $`X_{T'}\subseteq X_T`$, $`I_{T'}\supseteq I_T`$, and $`Y_{T'}\subseteq Y_T`$. We prove

```math
\lceil\log_2|T|\rceil\le\lfloor N(Y_T)/3\rfloor
\le\lfloor P_T/3\rfloor. \tag{1}
```

If a prescribed enclosing domain $`R`$ contains $`H_T`$, we can further replace $`P_T`$ by $`N(R)`$. Following PI519, it suffices to choose the same enclosing disk for all candidates.

The key point of the proof is that along each parent-child edge $`T\to T'`$, one can extract a connected pocket

```math
Q\subset Y_T,\qquad Q\cap Y_{T'}=\varnothing,\qquad
|Q|>A,\qquad N(Q)\ge3. \tag{2}
```

splitting by the exposed component $`O`$ of PI519 §3. If the shell shrinks, we take $`Q`$ to be a component of $`X_T\cap G_{T'}`$. It avoids both $`I_T\subseteq H_{T'}`$ and $`X_{T'}`$. If the shell on the retained side $`T'=T_+`$ remains unchanged, we take the component $`Q`$ of the deleted side $`X_T\cap G_{T_-}`$ inside $`O`$. In this case $`I_T\subseteq H_{T_-}`$ is still disjoint from $`Q`$, and $`Q\subset O\subset I_{T_+}`$. Here one cannot instead look for the set difference solely on the retained side. PI519 §2 yields a strict area bound and two real eigenfunctions, and the first eigenvalue on a connected open domain is simple, so there are at least one strictly lower eigenvalue and two modes right at the threshold, namely $`N(Q)\ge3`$.

For disjoint open subdomains, extending their respective $`H^1_0`$ low-lying spectral subspaces by zero and taking their sum makes the cross integrals of both the functions and their gradients vanish, so by the min-max principle $`N(Y_T)\ge N(Y_{T'})+N(Q)`$. Similarly for $`B_T,Y_T\subset X_T`$, we have $`P_T\ge N(Y_T)`$. If we take differences of $`P`$ directly, then $`N(X_T)\ge N(X_{T'})+N(Q)`$ when the shell shrinks, and $`N(B_{T_+})\ge N(B_T)+N(Q)`$ otherwise, while the other difference is non-negative, so $`P`$ also drops by at least three along each edge. Following the longest branch yields (1). Replacing $`N`$, which includes equality, by a strictly-less-than count here would fail to guarantee three dimensions in each chamber.

### 2 Selecting a Stronger Budget Componentwise

Along a tree branch, since $`Y_T`$ shrinks monotonically, the pockets extracted in (2) are pairwise disjoint. Each pocket is connected and therefore belongs to a single connected component $`C`$ of the initial $`Y_T`$. If $`h_C>0`$ pockets appear inside $`C`$, then $`h_CA<|C|`$ and $`3h_C\le N(C)`$. Consequently,

```math
\boxed{\displaystyle \lceil\log_2|T|\rceil\ \le\
\sum_{C\in\pi_0(Y_T)}
\min\big\{\lceil |C|/A\rceil-1,\ \lfloor N(C)/3\rfloor\big\}.} \tag{3}
```

where the sum is zero when there are no components. Even if one argues only that an open set has at most countably many components, only finitely many terms can be positive. Compared with taking the smaller of the global totals alone, (3) allows different components to be controlled by different budgets. This applies to the entire finite family sharing a far-field pattern or to any non-empty subfamily thereof. The components here depend on the actual candidates, and one cannot claim a one-sided certificate using only the unknown $`Y_T`$.

A corollary that can be used from a reference field is that if PI520 implies that all candidates satisfy $`D\subseteq S`$, then after adjoining $`S`$ to $`T`$ we have $`X_T=S`$. Grouping directly by the reference components $`S_j`$ in (2) gives

```math
\log_2|\mathcal D|\le\sum_j
\min\{\lceil |S_j|/A\rceil-1,\lfloor N(S_j)/3\rfloor\}.
```

This provides a quantitative version of PI520 §4, allowing many reference components to fail the uniqueness condition individually.

### 3 Independent Stress Testing and Remaining Questions

`check_pi521_g4_packing.py` independently reconstructs the fill, the shared complete components, and all jointly occupied cells in a two-dimensional integer grid model, and then explicitly verifies the pairwise disjointness of the pockets and the spectral direct sum along the tree branches, covering 2938 nodes, 2544 strictly shrinking shells, 330 unchanged-shell branches, and 601 residual-region separation nodes. During testing, we found that placing degrees of freedom at adjacent cell centers caused cross-boundary coupling and failed to model continuous Dirichlet extension by zero. We modified this to place degrees of freedom only at interior vertices whose four adjacent cells all belong to the open domain. We also checked the $`2,5,5`$ eigenvalues of the square to distinguish between strict and non-strict counts. The geometric model and floating-point eigenvalues serve only as cross-checks, while the proof relies on the continuous variational argument of §1.

Inequality (3) does not rule out the existence of one additional pocket with sufficient area and low-lying spectrum.

## PI522 · Breakdown of the One-Sided Forward-Flow Hypothesis on Non-Circular Walls

This work refutes a potential intermediate hypothesis and does not provide a counterexample with identical far-field patterns. The cross-sectional criterion of PI520 remains valid. The analytic family across varying wavenumbers k serves solely as a tool to construct and analyze the direct problem, without adding any data to the measurements.

### 1 Conclusions and Quantifiers

Fix a non-circular, single-component, regular real-analytic sound-soft obstacle S bounded by a Jordan curve. There exists a finite set of directions D depending on S such that every fixed $`d\notin D`$ admits an at most locally finite set of exceptional wavenumbers $`Z_d\subset(0,\infty)`$. For each $`k\notin Z_d`$, every arbitrarily thin exterior collar contains a non-empty open set on which

```math
J\cdot d<0,\qquad J=\operatorname{Im}(\overline U\nabla U).
```

holds. The exceptional wavenumbers may depend on the direction, and no common discrete set is claimed. For any given $`k_0,d_0`$, there exists a strictly convex non-circular ellipse for which this inequality occurs within any arbitrarily thin exterior collar. This conclusion can also be obtained from any fixed non-circular shape via rotation and sufficiently small scaling. The result does not evaluate the number of candidate obstacles sharing the same far-field pattern.

### 2 Wall Expansion

Take the canonical exterior mapping $`\Phi(\zeta)=c+a\zeta+O(\zeta^{-1}),\ a>0`$, where the real-analytic wall provides a regular conformal extension across the unit circle. A translation eliminates c, and the resulting global phase factor across the total field leaves J unchanged. Let $`d=e^{i\alpha}, X(\theta)=\Phi(e^{i\theta}), h=|X'|,\ q=\partial_\nu U,\ Q=hq`$. Here r is the distance along the outward normal to the obstacle, and the curvature follows the convention of the exterior parallel scale $`h(1+\kappa r)`$. The Helmholtz equation and the zero trace condition yield

```math
U(X+r\nu)=rq-\tfrac12\kappa r^2q+O(r^3).
```

where the second-order coefficient is a real multiple of q, so the normal flux is $`O(r^3)`$. Using $`\operatorname{Im}(\bar q q')=h^{-2}\operatorname{Im}(\bar Q Q')`$ along the tangent gives

```math
J(X+r\nu)\cdot d=
r^2\,\frac{d\cdot X'}{h^4}\operatorname{Im}(\bar Q Q')+O(r^3). \tag{1}
```

with all remainder terms uniform on local closed arcs at a fixed wavenumber. If $`d\cdot X'`$ changes sign at some point and $`\operatorname{Im}(\bar Q Q')`$ is non-zero there, taking a small closed sub-arc on one side yields the required open region.

### 3 Weighted Flux at Low Frequencies

In the circular parameterization with measure $`d\theta`$, write the single-layer operator $`S_k`$ with kernel $`(i/4)H_0^{(1)}(k|X-Y|)`$. Taking the outward normal to the obstacle, the actual total field satisfies $`S_k Q=e^{ikd\cdot X}`$. Set

```math
S_0(\theta,\varphi)=-\log|X(\theta)-X(\varphi)|/(2\pi),\quad
L=\log(2/(ka))-\gamma+i\pi/2 .
```

and denote by $`\Pi_0`$ the constant projection taking the mean value. For small positive k, we have

```math
S_k=S_0+(\log(2/k)-\gamma+i\pi/2)\Pi_0+\mathcal E_k,\qquad
\|\mathcal E_k\|_{H^2\to H^3}=O(k^2(1+|\log k|)). \tag{2}
```

Specifically, in the zero-order Bessel power series $`J_0(s)=\sum_{l\ge0}(-s^2/4)^l/(l!)^2`$, subtracting $`2(\log(s/2)+\gamma)J_0(s)/\pi`$ from $`Y_0(s)`$ leaves an even entire series without constant term, whose coefficients acquire at most an additional harmonic number factor. Decompose the logarithm of the distance into the logarithm of the circular chord length plus a smooth kernel, the latter being smooth on the entire torus by the regularity of the embedding. The squared Euclidean distance is itself smooth. The remainder thus consists of a smooth kernel plus a kernel of the form

```math
|e^{i\theta}-e^{i\varphi}|^2\log|e^{i\theta}-e^{i\varphi}|
\, b_k(\theta,\varphi)
.
```

For any fixed order, the smooth coefficient norm is $`O(k^2(1+|\log k|))`$. The non-zero Fourier modes of the circular logarithm are $`-1/(2|n|)`$, and multiplication by the squared chord length yields a second-order difference of $`O((1+|n|)^{-3})`$. Expanding the smooth coefficients into a double Fourier series, the norms of the left and right modulations on $`H^2,H^3`$ grow only polynomially and are absolutely summable. This yields (2), with the remainder being a compact operator on $`H^2\to H^3`$. This decomposition likewise provides a locally holomorphic family of operators on any compact segment of k near the positive real axis, using the same logarithmic branch.

We have $`S_0 1=-\log a`$. For a fixed $`\theta`$, the quotient $`(\Phi(\zeta)-X(\theta))/(\zeta-e^{i\theta})`$ has no zeros in the closed exterior domain and equals a at infinity, so the mean of the logarithm of its modulus is $`\log a`$. The circular chord-length logarithm has mean zero. Real symmetry leaves the zero-mean subspace invariant. On this subspace, $`S_0`$ is a circular convolution with symbol $`1/(2|n|)`$ plus a smooth kernel, and therefore has index zero on $`H^2\to H^3`$. If a density produces a zero trace, the zero total mass forces the logarithmic layer potential to decay, so the potential vanishes in both the interior and exterior by harmonic uniqueness, and the jump of the normal derivative implies that the density is zero. Consequently, the principal operator in (2) acts as multiplication by L on constants and has a fixed bounded inverse on the complementary subspace, making the full inverse uniformly bounded for sufficiently small k.

The key normalization is

```math
S_0(2a\cos(\theta-\alpha))=d\cdot X.
```

Take the interior solution $`d\cdot x`$ and write the exterior solution at $`x=\Phi(\zeta)`$ as

```math
d\cdot x-a\,\operatorname{Re}\big(e^{-i\alpha}(\zeta-1/\bar\zeta)\big).
```

The exterior solution decays and the two traces coincide, while the interior-minus-exterior jump of the outward normal derivative multiplied by h equals $`2a\cos(\theta-\alpha)`$. Subtracting the logarithmic layer potential of this zero-mean density yields a function that is harmonic on the whole plane and decays at infinity, which establishes the identity. Thus, by (2) and the embedding $`H^2(\mathbb T)\hookrightarrow C^1`$, we obtain

```math
\begin{aligned}
Q&=1/L+2ika\cos(\theta-\alpha)+O_{C^1}(k^2(1+|\log k|)),\\
\operatorname{Im}(\bar Q Q')&=-2ka\,\operatorname{Re}(1/L)\sin(\theta-\alpha)
+o(k/|\log k|).                          
\end{aligned} \tag{3}
```

### 4 Directions, Wavenumbers, and Strictly Convex Counterexamples

If $`d\cdot X'=0`$ and $`\sin(\theta-\alpha)=0`$ at the same point, then $`X'=ie^{i\theta}\Phi'(e^{i\theta})`$ implies $`\operatorname{Im}\Phi'=0`$. If the latter vanishes identically on the circle, the exterior maximum principle and the normalization at infinity force $`\Phi'`$ to be a real constant, meaning S is a circle. Hence, for a non-circular obstacle, there are only finitely many such angles, and we exclude the two radial directions for each. For any remaining direction, choose a maximum point of $`d\cdot X`$. A non-constant real-analytic function has a strict local maximum there, so its derivative changes sign without requiring non-zero curvature. By (3), the sign-change mechanism in (1) holds for small positive k.

For any such fixed direction and chosen maximum point, $`S_k:H^2\to H^3`$ forms an analytic Fredholm family of index zero on a cut plane containing the positive real axis. Using the convolution splitting in (2) and a rank-one constant-column update, we obtain a fixed invertible principal part plus an analytic compact remainder. Invertibility at small positive k implies that the inverse is meromorphic. Specifically, at each point invertibility can be restored by a finite-rank perturbation, reducing the problem locally to a finite analytic determinant; by analytic continuation from small positive k along the connected domain, the singular points are at most discrete. Outside this discrete set, the actual density Q coincides with this inverse solution. At the fixed angle, $`Q,Q'`$ can be viewed as meromorphic functions of k, and using the Schwarz reflection $`f^\#(k)=\overline{f(\bar k)}`$ gives

```math
(Q^\#Q'-Q(Q')^\#)/(2i).
```

By (3), this expression does not vanish identically, so the union of its real zeros, possible poles, and the operator singularities remains locally finite. This approach allows all single-layer exceptional wavenumbers to be absorbed into the exceptional set without directly inverting the operator at resonances.

Specifically, take $`\Phi(\zeta)=\zeta+i/(3\zeta)`$, which is the exterior mapping of a rotated non-degenerate ellipse. Choosing $`d=1,\theta=\tfrac12\arctan(1/3)`$ gives $`d\cdot X'=-\sin\theta+\cos\theta/3>0,\sin\theta>0`$. By (1) and (3), backward flow occurs strictly outside the wall for small k. Given $`k_0,d_0`$, choose the rotation $`Q_d`$ mapping 1 to $`d_0`$, and take the rescaled shape $`\sigma Q_d S`$ with $`\sigma k_0`$ lying within the aforementioned small-wavenumber regime. The spatial rescaling multiplies the flux vector by the positive factor $`1/\sigma`$ and rotates it, preserving the sign. The original problem still uses only a single fixed physical incident wave and takes no derivatives of measured data.

### 5 Independent Verification

The script `check_pi522_g4_backflow.py` solves the boundary integral equation using exact quadrature weights for the periodic logarithmic convolution and a smooth remainder, without using interior point sources. Using 117 and 185 nodes, it verifies the outward normal, the fourth power of the conformal scale factor, rotations, and scalings, and additionally tests aligned ellipses, circles, and multi-term Laurent exterior mappings. At $`k=0.01`$, the second-order coefficient in (1) is approximately $`-1.2662934921\,10^{-4}`$, while the leading low-frequency term is $`-1.2727099893\,10^{-4}`$. At wavenumbers 2 and 8, the leading-order prediction and the direct computation have opposite signs, showing that the low-frequency asymptotics cannot be extrapolated directly. The numerical results serve purely as an independent check.

This counterexample rules out the sufficient condition that convexity alone guarantees $`J\cdot d\ge0`$ globally, while leaving the full cross-sectional method of PI520 intact. It neither implies that the cross-sectional budget must fail nor constructs non-congruent obstacle pairs with identical far-field patterns.

## PI523 · One-Sided Enclosure Theorem and Real Energy Control for Arbitrarily Many Groups

Normalize the scale via $`x\mapsto kx`$, so that $`k=1`$. We only restrict the reference sound-soft obstacle S, while the position, size, and number of components of the rival D are all unknown, allowing any admissible open set.

### 1 Exact Ellipsoids for Local Coefficients

Partition the components of S into finitely many groups, with each group strictly contained in an open disk of radius a, and with positive distance between the disks. Grouping by the true boundary in the exact Green representation, we write the outgoing field of each group in cylindrical waves $`H_n=H_n^{(1)}`$ with coefficients $`b_n`$. Taking the center of the group as the origin, we write the regular incident field (comprising the original plane wave and the fields from other groups) as $`p_n J_n`$. Here $`p_n`$ are all coefficients of a single fixed actual solution, without introducing any new illumination. The trace is $`g_n=p_n J_n(a)+b_n H_n(a)`$. Suppose $`J_n(a)\ne0`$ holds for each n, and let v be the regular solution on the whole disk sharing the same trace. Extending the actual field U by zero inside the obstacles of this group to form $`\check U`$, we set $`F=\check U-v\in H^1_0(B_a)`$. Take $`Q(f)=\int_{B_a}(|\nabla f|^2-|f|^2)`$. By the weak equation for v, we have $`Q(F)=Q(\check U)-Q(v)`$. Taking the outward normal on the circle r=a in the direction of increasing radius, the Wronskian yields

```math
a(U_r-v_r)_n=\frac{2i b_n}{\pi J_n(a)}.
```

Hence for $`D_n=Y_n(a)/J_n(a)`$,

```math
\frac14 Q(F)=\sum_n(D_n|b_n|^2-\operatorname{Im}(b_n\bar p_n)),\qquad
\sum_n(|b_n|^2+\operatorname{Re}(b_n\bar p_n))=0. \tag{1}
```

The second identity is the imaginary part of the same complex boundary integral, which vanishes due to real energy and the zero boundary condition on the true wall. The first identity remains an identity for large a, without guaranteed nonnegativity. The spectral decomposition is $`\sum_l(\lambda_l-1)|\langle F,v_l\rangle|^2`$, where the negative terms arise precisely from the finite-dimensional real projection onto the modes $`\lambda_l<1`$ of the whole disk. We do not use these shared-trace formulas at frequencies where the shared-trace problem on the whole disk has a pole.

Taking $`a<j_{0,1}`$ and $`w_n=t-D_n>0,\ g=\sqrt{1+t^2}`$, we obtain $`Q(F)\ge0`$. Completing the square in (1) gives

```math
\sum_{n\in\mathbb Z} w_n\left|b_n+\frac{(t+i)p_n}{2w_n}\right|^2
\le\frac{g^2}{4}\sum_n|p_n|^2/w_n,\qquad
\|b\|_w\le g\|p\|_{1/w}. \tag{2}
```

The angular basis for all cylindrical waves is $`e^{in\theta}`$. To verify convergence, we expand the local source via integrals over the true boundary. A source radius of at most $`\rho<a`$ gives $`b_n=O((\rho/2)^m/m!)`$, where $`m=|n|`$. The regular field is bounded on a slightly larger circle $`\rho'>a`$, yielding $`p_n=O(m!(2/\rho')^m)`$. For a fixed positive argument, $`J_m(a)\sim(a/2)^m/m!`$ and $`-Y_m(a)\sim(m-1)!(2/a)^m/\pi`$, so both weighted norms are finite. The regular translations and the infinite sums in all formulas can be obtained from absolutely convergent expansions.

### 2 Constants for the Single-Group Proposal

We use [Nicholson's formula in NIST DLMF 10.9.30](https://dlmf.nist.gov/10.9.E30) and [the positive-kernel representation in 10.32.9](https://dlmf.nist.gov/10.32.E9). For real $`r>0`$,

```math
|H_n(r)|^2=\frac8{\pi^2}\int_0^\infty
K_0(2r\sinh u)\cosh(2nu)\,du.
```

Thus the modulus decreases with r and increases with $`|n|`$. Set $`R=3.83,t=3/2,\ B_i=\sum_n |H_n(R)|^i/w_n`$. For a single group we have $`|p_n|=1`$, and from the center and radius terms in (2) we obtain

```math
|s(x)|\le\frac{g}{2}(B_1+\sqrt{B_0 B_2}),\quad |x|\ge R. \tag{3}
```

At $`a=0.92`$ we have $`B_0<1.34178,\ B_1<0.55171,\ B_2<0.226951`$, and the bound in (3) is less than 0.99473. The total field has no zeros outside the circle. If a rival D in the same class has a closure point outside or on the circle, identifying the fields along the outward radial ray from a point of maximum radius would force the actual $`U_S=0`$ there, which is a contradiction.

### 3 Inter-Group Estimates for Arbitrarily Many Groups

Write $`d_{ij}=|c_i-c_j|,\ \epsilon=\max_i\sum_{j\ne i}d_{ij}^{-1/2}`$,

```math
D_w=\sum_{n\in\mathbb Z} (|n|!)^2/w_n .
```

We first prove that for $`r\ge12`$ we have $`\sqrt r\,|H_l(r)|\le A_l=\lfloor l/2\rfloor!\lceil l/2\rceil!`$ for all $`l\ge0`$. Setting $`x=r\sinh u`$ in the Nicholson integral, the kernel for $`r|H_l(r)|^2`$ contains $`\cosh(2lu)/\cosh u`$. For $`l\ge1`$ this ratio increases with u, and hence the integral decreases with r. For $`l=0`$ the ratio is at most one, and integrating the positive-kernel representation of $`K_0`$ yields the upper bound $`2/\pi`$. A script verifies at r = 12 that for $`l=1,2`$ the square roots of the two values are less than 0.799 and 0.804, respectively. The remaining cases follow by induction from the three-term recurrence and $`1+l/6\le\lceil(l+1)/2\rceil=A_{l+1}/A_l`$.

We use the following estimates only when $`d_{ij}\ge24`$. The absolute value of the entries of the Graf regular translation matrix is $`|H_{m-n}(d_{ij})|`$, which can also be obtained by the center differentiation method in the appendix of PI520. Since $`A_{|m-n|}\le A_{|m|+|n|}\le |m|!|n|!`$, the $`\ell^2(w)\to\ell^2(1/w)`$ norm of the translation is at most $`D_w/\sqrt{d_{ij}}`$. Setting $`X=\max_i\|b_i\|_w`$, we have

```math
X\le g(\sqrt{B_0}+D_w\epsilon X).
```

For a point lying simultaneously outside all R-circles, we choose the nearest center i, so that the distances to the remaining centers are at least $`d_{ij}/2`$. Weighting the nearest group with $`B_2`$ and using the above factorial bounds for the remaining groups, we obtain

```math
|s(x)|\le\frac{g\sqrt{B_0}\,(\sqrt{B_2}+\sqrt{2D_w}\epsilon)}
{1-gD_w\epsilon}. \tag{4}
```

All four parameter sets used for the upper bounds keep the denominator positive. The last column in the table deliberately reduces the denominator further to $`1-2gD_w\epsilon`$.

| a | $`\epsilon`$ limit | $`D_w`$ upper bound | (4) upper bound | Coarser upper bound |
|---|---:|---:|---:|---:|
| 0.25 | 0.20 | 0.498 | 0.752 | 0.963 |
| 0.65 | 0.04 | 1.082 | 0.890 | 0.972 |
| 0.80 | 0.015 | 1.439 | 0.952 | 0.992 |
| 0.92 | 0.0004 | 1.842 | 0.998 | 0.9991 |

### 4 From Enclosure to Uniqueness and Tail Verification

All the large disks are mutually disjoint. The exterior open set is connected. If $`\overline D`$ extends outside the union of these open disks, we first consider the case where some point lies strictly outside the union of the closed disks. Following a path in the exterior of the union of the closed disks from infinity to this point, the first encounter with $`\overline D`$ forces $`U_S=0`$. If contact occurs only on one of the large circles, approaching locally from the exterior of the large circle and identifying the fields by connectivity also yields a contradiction. Therefore, both candidates together with their common fill lie strictly inside the union of the large disks. If they differ, PI519 §2 provides at least one true connected gap lying within a single large disk, which requires $`N_{\le1}\ge3`$. However, $`j_{1,1}>3.83`$, so this disk has only one Dirichlet mode not exceeding 1. This disk spectral conclusion also follows from angular separation of variables, the monotonicity of the radial Rayleigh quotient with respect to the angular order, and $`J_0'=-J_1`$. To verify the bound on $`j_{1,1}`$, we use $`u=x^2/4`$, and the lower bound for $`8J_2(x)/x^2`$ on $`0<x\le3.83`$ is the decreasing function $`1-u/3+u^2/24-u^3/360>0`$. Hence $`J_1(x)/x`$ is decreasing, and its value at the right endpoint is positive.

The script `check_pi523_g4_container.py` uses 256-bit real and complex ball arithmetic to verify the signs in (1) and rigorously checks all constants in conjunction with analytic tail bounds. The $`n=0`$ term is computed separately, noting that $`Y_0(0.92)>0`$. All four values of a are less than 1. By the initial values and recurrence relations, $`Y_n<0`$ for $`n\ge1`$, and $`(-Y_{n+1})/(-Y_n)\ge n/a`$. The alternating power series gives $`0<J_{n+1}/J_n\le a/(n+1)`$. Since $`-D_{10}>19t`$ and the sequence increases thereafter, we have

```math
\frac{w_n}{w_{n+1}}\le \frac{20a^2}{19n(n+1)},\qquad n\ge10.
```

When weighted by squared factorials, the ratio of adjacent terms is at most $`22a^2/19<1`$. Using $`|H_{n+1}(R)|/|H_n(R)|\le1+2n/R`$, the ratio for the first three sums is at most $`2a^2(2/R+1/10)^2<0.656`$. Beyond the explicitly included 10th order, we bound the remainder by a geometric series, accounting for both positive and negative orders.

After restoring the physical scale, $`a`$ is the wavenumber multiplied by the enclosing radius of each group, and $`d_{ij}`$ is the wavenumber multiplied by the physical distance. One may take arbitrarily many groups and increase the distances between them, with no uniform upper bound on the total diameter, total area, or number of components. This provides a one-sided sufficiency theorem subject to a reference layout condition, without ruling out negative spectral terms for dense large groups.

## PI524 · Tangential Double Zeros Confine Unknown Candidates to a Low-Spectrum Rectangle

### 1 Proposition and Orientation

If the closure of a reference sound-soft obstacle S is contained in an open disk whose radius times $`k`$ is $`1.45`$, then any competing obstacle D in the same admissible class sharing the same far-field pattern equals S. Only S is constrained. Below we rescale to $`k=1`$, translate and rotate the common coordinates so that the incident wave is $`p=e^{ix}`$ (up to a common constant phase factor), the center of the disk is at the origin, and $`a=1.45`$. If an obstacle is empty, it is separated from nonempty ones within the shared far-field pattern. Below we treat the nonempty case.

Applying PI523 (2), we set $`t\in\{2,5/2,3\}, w_n=t-Y_n(a)/J_n(a)`$ and

```math
C=\frac{\sqrt{1+t^2}}2\left(\sum_n w_n^{-1}\right)^{1/2},\qquad
L_l(r)^2=\sum_{n\in\mathbb Z}|H_{|n|+l}^{(1)}(r)|^2/w_n .
```

with radius $`a<j_{0,1}`$, which follows immediately on this interval from $`J_0(r)\ge1-r^2/4`$. Hereafter $`H_j=H_j^{(1)}`$. Each weight is strictly positive, and for $`t=5/2`$, on $`r\ge12`$ we have $`|s_S|\le 2 C L_0(12)<0.926`$, as shown in Section 3. The radial ray from a point of D of maximum modulus to infinity lies in the common exterior domain, so this point cannot lie in $`r\ge12`$. Similarly, on a horizontal or vertical supporting line of D, if a contact point $`X`$ satisfies $`r>a`$, the outward parallel ray does not necessarily avoid S. Consequently, below we use supporting lines only when the **entire line** avoids the closed disk. In this case, the outer half-plane lies in the common unbounded exterior domain, and the two fields coincide on the smooth exterior side of D near the contact point, which by continuity and the zero trace on the true boundary yields

```math
U_S(X)=\partial_e U_S(X)=0
```

where $`e`$ is a fixed unit tangent vector. The curvature may vanish. Only the original incident wave is used, and no new observations are introduced.

### 2 Interval Certificate for the Support Function

Take $`N=20,\ f_n=H_n(r)e^{in\theta}`$ (with signed integers) and $`j_n=(f_n,\partial_e f_n)^T`$. Let the columns of $`M`$ be $`j_n/\sqrt{w_n}`$, and set $`Q=(p,\partial_e p)^T-\frac{t+i}{2}\sum_{|n|\le N}i^n j_n/w_n`$. By completing the square for the ellipsoid, the true jet has the truncated part $`Q+Mu`$ with $`\|u\|\le C`$. The two omitted components are bounded respectively by

```math
T_l=2 C_{\max}\left(\sum_{|n|>N}|H_{|n|+l}(2.34)|^2/w_n(2)\right)^{1/2},\quad l=0,1 ,
```

where $`C_{\max}`$ denotes the maximum upper bound over the three values of t. This uses the fact that the weighted norm of the total outgoing column is at most $`2C`$, and that $`|H_n|`$ increases with $`|n|`$ and decreases with r. For mixed derivatives in any l real unit directions, $`|D^l f_n|\le |H_{|n|+l}|`$, because $`\partial_x\pm i\partial_y`$ raises or lowers the signed order by 1, so each real directional derivative is simply the sum of the two terms with coefficients of modulus $`1/2`$. Thus for a constant row vector $`b=(b_0,b_1)`$ it suffices to verify

```math
F(X)=\Re(bQ)-C\|bM\|_2-|b_0|T_0-|b_1|T_1>0. \tag{1}
```

On each small rectangle, we evaluate $`b=Q^*\operatorname{adj}(MM^*)`$ at the center $`X_0`$ and keep it fixed. Both real and complex balls are evaluated using rigorous enclosure arithmetic, C is replaced by an upper bound, and only upper bounds are needed for the tails. Let $`s=\|bM(X_0)\|>0`$, with half-side lengths $`d_x,d_y`$ and $`\delta^2=d_x^2+d_y^2`$. Over the entire small rectangle, the loss of (1) from its value at the center is at most

```math
d_x|F_x|+d_y|F_y|+
\frac{\delta^2}{2}\left[
|b_0|(1+2CL_2)+|b_1|(1+2CL_3)
+\frac C s (|b_0|L_1+|b_1|L_2)^2
\right]. \tag{2}
```

where the gradient is evaluated only at the center and $`L_l`$ is evaluated at the lower bound of the radius over the entire box. The proof proceeds by first taking a first-order Taylor expansion for each of $`Q,M`$, noting that the weighted coefficient norm of the center column is at most C, and adding the ball radius C to obtain two terms with $`2C`$. After removing the second-order matrix remainder via the triangle inequality, we apply $`\|v+u\|\le s+\Re\langle v,u\rangle/s+\|u\|^2/(2s)`$ with $`\|v\|=s`$ to the remaining linear term. This avoids assuming invertibility of the matrix at neighboring points.

In the computation, $`G=MM^*`$ has bottom-left entry $`e_r\sum H'_n\overline{H_n}/w_n`$ and bottom-right entry $`e_r^2\sum |H'_n|^2/w_n+e_\theta^2\sum n^2|H_n|^2/(r^2w_n)`$. Cross terms of opposite orders cancel. For the center field, $`(-i)^nH_{-n}=i^n H_n`$, which can be combined into cosines. We differentiate its polar gradient and Hessian respectively. An independent script verifies the formulas above from the Cartesian raising and lowering relations for signed orders. It suffices to compute for $`y\ge0`$, because reflection merely permutes the columns up to signs and also reverses the sign of the vertical derivative, leaving the separation test between the jet ellipsoid and the origin invariant. This does not assume that S is symmetric.

### 3 Tail Sums, Full Coverage, and Spectral Contradiction

The alternating series for $`J_n(a)`$ gives $`0<J_{n+1}/J_n\le \frac{a}{2(n+1)}(1-a^2/(4(n+1)))^{-1}`$. After checking the initial values at orders 1 and 2, induction yields $`Y_n(a)<0`$ for $`n\ge1`$, along with $`Y_{n+1}/Y_n\ge n/a`$, and for $`n\ge3`$ the lower bound can be replaced by $`(2n/a)(1-a^2/(2n(n-1)))`$. At $`n=20`$ we have $`-Y_n/J_n>20\max t`$, which increases thereafter, so that for $`n\ge20`$ we obtain $`w_n/w_{n+1}<0.62/n^2<1/500`$. For $`l\le3`$ and $`r\ge2.34`$, by the three-term recurrence and the monotonicity of the modulus, the ratio of successive terms by order in $`L_l^2`$ is at most $`0.62(1/20+2(1+3/20)/2.34)^2<0.7`$. Beyond the final order, we bound the tail by $`1/499`$ or $`7/3`$ times the 20th-order term, including both positive and negative orders. The resulting upper bounds for the omitted jet components are $`T_0<0.0000709,\ T_1<0.001208`$.

The script `check_pi524_g4_tangent.py` uses 136-bit Arb ball arithmetic and rational endpoints. Starting from the following three complete closed rectangles, it recursively bisects along the longer side, stopping on a box only when it already lies in $`r>12`$ or passes (1)–(2) for some t with a margin of $`10^{-6}`$. Floating-point arithmetic only suggests radial buckets, and each bucket is re-verified using rigorous ball arithmetic for the lower bound or uses the initial geometric lower bound 2.34. The maximum depth is 32, any failure triggers an error, and thin strips are never skipped.

| Region | e | Leaves |
|---|---|---:|
| $`[8.95,12]\times[0,12]`$ | vertical | 536 |
| $`[-12,-3.4]\times[0,12]`$ | vertical | 1080 |
| $`[-12,12]\times[2.34,12]`$ | horizontal | 6706 |

Consequently, $`\overline D`$ lies strictly inside $`(-3.4,8.95)\times(-2.34,2.34)`$. Both S and the common fill also lie inside this rectangle. The third Dirichlet eigenvalue of the rectangle satisfies

```math
\min\{(3\pi/12.35)^2+(\pi/4.68)^2,\;(\pi/12.35)^2+(2\pi/4.68)^2\}>1 .
```

If the two obstacles were distinct, a connected complete pocket from PI519 §2 would require a three-dimensional spectral subspace with eigenvalue at most 1, and zero extension would contradict the min-max principle.

The 396 double-precision cross-checks in `check_pi524_g4_jets.py` serve only as an independent verification of the formulas. Along the vertical tangent at $`(8,0)`$, the two-jet criterion fails simultaneously for all three values of t, so the upstream method cannot be applied directly to forcibly shorten the forward edge. Compared to PI523, the present step newly incorporates the second zero constraint along supporting lines, and never mistakes finite configurations for a proof over the full admissible class.
