# How two nodal curves give the same far field

[中文](college.zh.md) · [PDF](college.en.pdf) · [TeX](tex/college.en.tex) · [Index / 目录](README.md)

Calculus, linear algebra, complex numbers and Fourier series suffice for the computations in this guide to PI525. We point to the extra infinite-dimensional arguments where they enter.

## 1　Start with a half-line

Solve $`u''+u=0`$ on the right of a wall at $`a`$, with incoming wave $`e^{-ix}`$ and condition $`u(a)=0`$. Substitution into $`u=e^{-ix}+ce^{ix}`$ gives $`c=-e^{-2ia}`$. Move the wall to $`a+\pi`$. The reflection coefficient stays the same. Even the solutions agree on the common half-line.

In the plane the wall is a curve. To move it, we want the real and imaginary parts of one complex wave to vanish together along a closed curve. Two arbitrary curves of zeros would typically meet only at isolated points. The construction begins with a wave with two nodal walls and moves both walls together.

## 2　One complex field, two boundary conditions

Take $`k=1`$ and $`d=(1,0)`$. The total field is $`U=p+s`$, where $`p(X)=e^{iX_1}`$ and $`s`$ is outgoing. The sound-soft condition is $`U|_{\partial D}=0`$. Outside the obstacle, $`(\Delta+1)U=0`$. The far-field observation in direction $`\omega`$ is the complex coefficient $`F`$ in

```math
s(r\omega)=\frac{e^{ir}}{\sqrt r}\big(F(\omega)+o(1)\big).
```

Keep a group of disks $`B`$ fixed. Choose $`\overline H\subset O`$, both at positive distance from the disks. Suppose the total field of $`B\sqcup H`$ vanishes also on $`\partial O`$. Outside $`B\sqcup O`$ it still meets every requirement. Uniqueness of the exterior Dirichlet problem identifies this restriction as the physical solution of the second experiment. The two functions $`F`$ agree pointwise.

![The same array of dark disks surrounds two different central domains. The dashed curve is a second nodal curve in A. The shapes, disk count, radii and spacing are schematic.](figures/geometry.en.png)

*The same array of dark disks surrounds two different central domains. The dashed curve is a second nodal curve in A. The shapes, disk count, radii and spacing are schematic.*

**Exercise.** Does this conflict with forward uniqueness? No. The forward problem fixes the obstacle and asks for a unique solution. The inverse question asks whether changing the obstacle must change the observation.

## 3　Why use angular mode one?

In polar coordinates put $`v=f(r)e^{i\theta}`$. The Helmholtz equation reduces to

```math
r^2f''+rf'+(r^2-1)f=0.
```

The standard regular solution is $`J_1(r)`$. Since $`J_1(r)\sim r/2`$ near zero, $`v_0=J_1(r)e^{i\theta}`$ is regular at the origin. Its first two positive zero radii are $`a\approx3.8317`$ and $`b\approx7.0156`$. Both are simple, since otherwise uniqueness of the second-order initial value problem would give $`J_1\equiv0`$.

![The first two positive zeros of the Bessel function of the first kind of order one bound the reference shell. This graph shows the radial factor of the local reference mode.](figures/radial.en.png)

*The first two positive zeros of the Bessel function of the first kind of order one bound the reference shell. This graph shows the radial factor of the local reference mode.*

On the reference shell we already have two real eigenfunctions, $`J_1(r)\cos\theta`$ and $`J_1(r)\sin\theta`$. Sending $`v_0`$ into the experiment directly would change the problem. The only incoming wave from infinity is $`p`$. We first solve for two walls in a local background close to $`v_0`$. We then synthesize such a background and solve the coupled equations.

## 4　Moving an entire wall

Write $`L=\log(b/a)`$ and identify the plane with the complex plane. Let

```math
P_g(x+i\theta)=ae^{x+i\theta}(1+g(x+i\theta)),\qquad 0\le x\le 2L.
```

For a small periodic holomorphic perturbation $`g`$, the walls are the images of $`x=0,L`$. The auxiliary endpoint $`2L`$ is for estimates. Given a local background $`v`$, first solve for the scattered wave $`s_g[v]`$ of the inner wall. Then measure the residual on the outer wall.

At $`g=0,v=v_0`$ write $`h,l`$ for the relative normal displacements. After multiplying the outer trace by $`e^{-i\theta}/J'_1(b)`$, the first variation of its $`n`$-th Fourier coefficient is

```math
b l_n-C R_{|1+n|}h_n,\qquad
 C=\frac{aJ'_1(a)}{J'_1(b)},\quad
 R_j=\frac{H^{(1)}_j(b)}{H^{(1)}_j(a)}.
```

The first term comes from moving the outer wall itself. The second is the outgoing response to motion of the inner wall, evaluated at the outer one. Here $`H^{(1)}_j`$ is an outgoing radial solution.

Since $`h,l`$ are real, pair the positive and negative Fourier modes. The two key coefficients contain $`R_{n+1}`$ and $`\overline{R_{n-1}}`$. Their moduli are distinct and after multiplication by $`e^{nL}`$ they tend to $`e^{-L},e^L`$, respectively. This gives a uniform bound for the inverses of the two-by-two matrices. First we need the output to tolerate this exponential weight. Section 1.2 of the paper proves it using $`d(x)=\min(x,2L-x)`$.

**Try the estimate.** For $`n\ne0`$, the triangle inequality gives

```math
e^{|n|d(x)} e^{-|n||x-y|} e^{-|n|d(y)}\le1.
```

Divide by $`2|n|`$ and integrate over $`0\le y\le2L`$. The right side becomes $`L/|n|`$, the gain needed to pay for a derivative. A bound at width $`L-\varepsilon`$ would leave an unbounded factor $`e^{n\varepsilon}`$.

There is one remaining real condition in mode zero. An implicit function theorem first makes the normalized outer trace a constant $`ic`$, $`c`$ real. Flux conservation for a real potential gives $`c`$ times a factor close to $`2\pi b(J'_1(b))^2`$ equal to zero. Hence $`c=0`$. We have an exact rule $`g=\mathcal G(v)`$ for choosing the walls that varies differentiably with the background.

## 5　How a ring of disks selects an angular mode

Put $`N`$ centers on a circle of radius $`R=N/5`$ at angles $`\theta_j=2\pi j/N`$. The two-dimensional kernel has a logarithmic term near zero. Very small positive radii can therefore tune the response. Take

```math
h_j=2+\cos(\theta_j-R\cos\theta_j),\qquad
 \rho_j=\exp\!\left(-\frac{\pi N}{2M\sqrt R\,h_j}\right).
```

These $`h_j`$ are disk weights, unrelated to the displacement coefficients above. Write $`e(\theta)=(\cos\theta,\sin\theta)`$. The leading field near the center contains the factor

```math
h_j e^{iR\cos\theta_j}
 =2e^{iR\cos\theta_j}+\frac12 e^{i\theta_j}
   +\frac12 e^{-i\theta_j} e^{2iR\cos\theta_j}.
```

Multiply by $`e^{-ie(\theta_j)\cdot X}`$ and average. The two rapidly oscillating terms tend to zero. Fourier expansion of the middle term leaves $`-iv_0(X)/2`$. Including the outgoing kernel coefficient gives the leading focused wave $`\lambda v_0`$, with $`|\lambda|=M/\sqrt{2\pi}`$.

Two errors still need attention. Discrete and integral averages differ slightly. Each disk also receives waves from the others. Section 2 bounds the disk interaction matrix by $`O(N^{1/3})`$ and the inverse factor on disk averages by $`O_M(N^{-1/2})`$. Their product is $`O_M(N^{-1/6})`$, which tends to zero. The boundary integral equation solves for all remaining angular modes as well.

## 6　Why approximation suffices

Let $`K_N`$ take input near the disks to their scattered correction in the central region. The central obstacle also sends waves back to the disks. The normalized local background must satisfy

```math
v=\frac{p+K_Np}{\lambda}+K_Ns_g[v],\qquad g=\mathcal G(v).
```

The first term can be put in the neighborhood from Section 4. After fixing $`M`$, the second term and its shape derivative are $`O_M(R^{-1/2})`$ on bounded sets. Choose $`M`$ large first, then a large finite $`N`$. The resulting iteration is a contraction. When the changes at least halve at each step, a geometric series bounds the sum of all later changes. The limit satisfies the equations exactly.

There are two limits here. Letting $`N\to\infty`$ shows that some finite array suffices. Holding that array fixed, a limit of iterates determines the exact curves. Undoing the normalization by $`\lambda`$ restores the physical incoming term $`p`$. Section 2 now applies.

## 7　Check your understanding

**Why not match at just a few angles?** A finite sample can miss Fourier modes. Here the identity holds throughout the common exterior.

**What if we remove all shared disks?** We lose the synthesis mechanism in Section 5. The construction leaves the question for one connected obstacle on each side undecided.

**How do we recover any prescribed wavenumber and direction?** Choose a rotation $`Q(1,0)=d`$ and set $`X=kQ^Tx`$. Then $`\Delta_x=k^2\Delta_X`$ and $`e^{iX_1}=e^{ikd\cdot x}`$. Rotate both configurations and rescale them by $`1/k`$. Pointwise agreement in the far region persists.
