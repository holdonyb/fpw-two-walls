# A proof guide to the two-wall construction

[中文](proof.zh.md) · [PDF](proof.en.pdf) · [TeX](tex/proof.en.tex) · [Index / 目录](README.md)

This guide rearranges PI525 by logical dependence. It can be read backwards from the final field identity or forwards from the local shape problem. Estimates and equation numbers refer to the [paper](paper.en.md).

## 1　What would suffice?

Normalize to $`k=1,d=(1,0)`$ and put $`p(X)=e^{iX_1}`$. Seek a finite array $`B_N`$, two separated walls $`\partial H,\partial O`$ and an outgoing field $`s`$. Require $`\overline H\subset O`$, $`\overline O\cap\overline B_N=\varnothing`$, and require $`p+s`$ to solve Helmholtz outside $`B_N\sqcup H`$ and to vanish on every disk and both central walls. At this stage the outer wall lies inside the first exterior.

Strict inclusion makes the obstacles different. Restricting the field to the exterior of $`B_N\sqcup O`$ gives the second solution. Using the same field on two open sets avoids any inversion of far-field data. For a uniqueness statement quantified over pairs of admissible solutions, those two witnesses already give the negation. Forward uniqueness further identifies them with the usual scattering map.

## 2　Two operators to couple

Let $`a,b`$ be the first two positive zeros of $`J_1`$, and $`L=\log(b/a),T=2L,A=ae^T`$. The background space $`\mathcal V`$ is the closed subspace of $`L^2(B_{4A})`$ consisting of Helmholtz solutions. The reference background $`v_0=J_1(r)e^{i\theta}`$ scatters trivially at the inner circle. Use the conformal chart $`P_g(\xi)=ae^\xi(1+g(\xi))`$ at $`x=\Re\xi=0,L`$ to describe both walls.

**Local wall selection.** The unique outgoing field $`s_g[v]`$ has inner trace $`-v`$. Find $`g=\mathcal G(v)`$ so $`v+s_g[v]`$ vanishes on the outer wall as well. This operator needs only the central ball.

**Passive scattering.** The exact outgoing correction $`W_N[f]`$ takes the value $`-f`$ on every disk wall. Write $`K_N f=W_N[f]|_{B_{4A}}`$. Its input is needed only near the disks. These input domains differ. The return wave sent to the array is the central outgoing field. Evaluating a background defined only on the ball at a remote disk would be unjustified.

## 3　Three issues for local wall selection

### 3.1　Endpoint regularity and exponential width

Equations (1)–(4) start with the actual exterior problem. The outgoing Dirichlet-to-Neumann map closes a fixed annulus. The Fredholm alternative and flux uniqueness give a bounded inverse. A small Lipschitz displacement extends the moving coordinates, and analytic dependence of the coefficients controls the weak solution in $`H^1`$. A Green representation with separated sources and targets gives an $`H^s`$ trace at $`x=T`$. This avoids any algebra assumption on general two-dimensional $`H^1`$ functions.

For $`V=(v+s_g[v])\circ P_g`$ we have

```math
(-\partial_x^2-\partial_\theta^2)V=C_gV,\qquad C_g=|P_g'|^2 .
```

Weight mode $`n`$ by $`e^{|n|d(x)}`$, where $`d(x)=\min(x,T-x)`$. Take the supremum in $`x`$ before the squared sum with weight $`\langle n\rangle^s`$. Convolution controls products. The positive kernel for the high-mode Dirichlet inverse is bounded by $`e^{-|n||x-y|}/(2|n|)`$. After inserting the ratio of weights its integral is at most $`T/(2|n|)`$. This recovers the derivative spent on $`P'_g`$.

The reference coefficient $`C_0`$ depends only on $`x`$. Choose a large cutoff, then a small deformation, so the high-mode integral equation contracts. Retain the low-mode projection of the physical solution. Unweighted $`L^2`$ uniqueness identifies its high modes with the weighted solution, and modewise continuity permits evaluation at $`x=L`$. This gives the exact $`e^{L|n|}`$ output weight without trying to invert a possibly resonant Dirichlet problem on the entire auxiliary annulus.

### 3.2　The real-linear inverse and a last scalar

The relative displacements $`h,l`$ are the values of $`\Re g`$ at the two walls. Normalize the outer trace to $`\mathcal F=e^{-i\theta}V(L,\theta)/J_1'(b)`$. For $`n>0`$ the matrix for $`e^{nL}(\delta\mathcal F_n,\overline{\delta\mathcal F_{-n}})`$ in the coordinates $`(h_n,e^{nL}l_n)`$ is

```math
\begin{pmatrix}
 -C e^{nL}R_{n+1}&b\\
 -C e^{nL}\overline{R_{n-1}}&b
 \end{pmatrix},\qquad
 C=\frac{aJ_1'(a)}{J_1'(b)},\quad R_j=\frac{H_j^{(1)}(b)}{H_j^{(1)}(a)} .
```

A positive-weight comparison in Nicholson's integral gives $`|R_{j+1}|<|R_j|`$, ruling out degeneration at every fixed order. The large-order limits $`e^{nL}R_{n\pm1}\to e^{\mp L}`$ bound the inverses uniformly. Both statements matter. The real part of the constant mode has multiplier $`b(1-R_1^2)\ne0`$. The constant shape parameter is real to fix the rotation freedom.

The implicit function theorem gives $`\mathcal F=ic`$. Green's identity in the shell uses only the zero inner trace and reality of the potential. It gives

```math
0=-cJ'_1(b)\Re\int_0^{2\pi}e^{-i\theta}V_x(L,\theta)\,d\theta.
```

At the reference field the real part of the integral is $`2\pi bJ'_1(b)`$. It remains nonzero nearby, hence $`c=0`$. Using a zero outer trace to derive this identity would make the argument circular.

### 3.3　Upgrading the inner wall to real analyticity

The outer wall is the image of an interior line in the holomorphic strip. The inner wall is at an endpoint, where we so far have Sobolev regularity. Once the final background is fixed and known to extend to $`B_{5A}`$, rotate it by $`v_\alpha(X)=e^{i\alpha}v(e^{-i\alpha}X)`$. This is real analytic in the background space on the smaller ball. Covariance and local uniqueness give $`\mathcal G(v_\alpha)(\xi)=\mathcal G(v)(\xi-i\alpha)`$. Factorial derivative bounds on the left yield extra exponential decay for $`g_n`$. This is a regularity argument for one fixed background. No additional incident directions enter the measurement.

## 4　How accurate is the disk synthesis?

The centers in (6) lie on the circle $`R=N/5`$. Their minimum spacing tends to $`2\pi/5`$, and the largest radius is $`O(\exp(-c\sqrt N/M))`$. Use angular probability measure and the outgoing kernel $`H_0^{(1)}`$. Split the boundary operator into exact self-interactions, a matrix of inter-disk center values acting on averages, and a kernel remainder.

**Interference.** The circulant matrix norm is the maximum modulus of discrete Fourier sums. For $`l\le N^{2/3}`$ use $`\sum l^{-1/2}=O(N^{1/3})`$. On a dyadic block $`P\le l<2P`$ the second phase difference is of size $`P/N^2`$. Set aside first differences within $`\sqrt P/N`$ of $`2\pi\mathbb Z`$ and sum by parts on the remaining runs. Including the omitted terms gives an unweighted bound $`O(N/\sqrt P)`$ per block. The amplitude reduces it to $`O(N/P)`$. Summing gives $`O(N^{1/3})`$ uniformly over discrete frequencies.

**Self-interaction.** The inverse on averages is $`O_M(N^{-1/2})`$. On nonzero modes the logarithmic kernel multiplier is $`-i/(\pi|n|)`$. The inverse from mean-free $`H^1`$ to mean-free $`L^2`$ is uniformly bounded. The inter-disk center matrix acts only on averages. Preconditioning thus makes the perturbation $`O_M(N^{-1/6})+O(N\rho)`$, with $`\rho`$ the maximum disk radius. A Neumann series gives the full density. The subtraction of exponents uses the inverse on averages specifically.

**Angular phase.** The disk weight multiplied by the central plane-wave phase leaves one slow term $`e^{i\theta}/2`$ and two fast terms. The integrals of the fast terms tend to zero and the discrete aliasing error is exponentially small. The slow term integrates to $`-iv_0/2`$. Hence $`\lambda=-M\sqrt{2/\pi}\,e^{i(R-\pi/4)}/2`$ and

```math
\left\|\frac{p+K_Np}{\lambda}-v_0\right\|_{\mathcal V}
 \le C_A/M+C_{M,A}N^{-1/6}.
```

Equation (8) solves the boundary problem exactly. Equation (11) selects parameters.

## 5　Closing the loop and checking all walls

Set $`v_f=(p+K_Np)/\lambda`$ and $`T_gv=K_Ns_g[v]`$. The central wave and its shape derivative decay as $`O(R^{-1/2})`$ at the disks, while (9) controls the disk-to-ball operator uniformly. Thus

```math
v(g)=(I-T_g)^{-1}v_f,\qquad g=\mathcal G(v(g)).
```

Choose a closed ball and background tolerance by the local theorem, then $`M`$ to control the first error, then finite $`N`$ to control the second error and the feedback with its derivative. Equation (12) contracts the closed ball into itself. Denote the solution by $`g_*,v_*`$. The background extends to a larger ball since all disk sources lie outside it.

Let $`s_c=\lambda s_{g_*}[v_*]`$, $`W=W_N[p+s_c]`$, $`U=p+s_c+W`$. In the central region $`p+W=\lambda v_*`$, so $`U=0`$ on both central walls. On each disk the exact boundary equation gives $`U=0`$ as well. The outgoing part is $`s_c+W`$ and the incident term at infinity is precisely $`p`$. Component closures are disjoint in each configuration and the exterior is connected. Transform both obstacles by $`Q/k`$, where $`Q(1,0)=d`$, to obtain witnesses for the original parameters.

## 6　Which parts could a checker omit?

Remove all simulations, the historical ledger, replication and spectral splitting. The counterexample still follows. Remove the width estimate, the small factor on averages, flux elimination or the feedback equation, and one step of this proof loses its justification. The formal development uses some different intermediate constructions. The [formalization guide](lean.en.md) starts at the terminal statement in real coordinates.
