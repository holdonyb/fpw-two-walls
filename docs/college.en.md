# Can we make a nearly quiet circle exactly quiet?

[中文](college.zh.md) · [PDF](college.en.pdf) · [TeX](tex/college.en.tex) · [Index / 目录](README.md) · [Lab · download and open](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/lab.html) · [Worked examples](../tools/worked_examples.py) · [Background lessons](background.en.md) · [Collected edition with return links](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/volume.en.pdf)

A ring in a wave field is quiet to within a few thousandths. Reshape the object inside and redraw the ring. Can you make the field **exactly zero at every angle**?

Work through Sections 3 and 4 on paper. Bring calculus, complex numbers and linear algebra. We will introduce Fourier coefficients, outgoing waves and weighted norms as we need them. The numbered sections give the route. Their subsections stop for a derivation or a worked problem.

<a name="folio-01"></a>

## 1　Two walls that sound alike on a half-line

A wave arrives from the right. A wall stands at $`x=a`$. For $`x>a`$ we have

```math
u''+u=0,\qquad u(x)=e^{-ix}+c\,e^{ix},\qquad u(a)=0.
```

Substitution gives the reflection coefficient $`c=-e^{-2ia}`$. Move the wall right by $`\pi`$ and it stays the same. Indeed the old solution already vanished at $`a+\pi`$. Shorten the domain and it still works.

In the plane, outside an obstacle $`D`$, the total field $`U=p+s`$ satisfies

```math
(\Delta+1)U=0,\qquad p(X)=e^{iX_1},\qquad U|_{\partial D}=0.
```

The scattered part $`s`$ must radiate outwards. At large distances $`s(r\omega)=r^{-1/2}e^{ir}(F(\omega)+o(1))`$. We retain the phase of $`F`$. If $`U`$ also vanishes on a curve $`\partial O`$ surrounding the obstacle $`H`$, we can repeat the half-line trick. Keep any distant obstacles $`B`$ in both experiments.

![Only the central filling changes. The fields agree at X and everywhere else in the common exterior. The gold disks are schematic in number, radius and spacing.](figures/samefield.en.png)

*Only the central filling changes. The fields agree at X and everywhere else in the common exterior. The gold disks are schematic in number, radius and spacing.*

Two real functions typically have isolated common zeros. Think of $`x+iy`$, which vanishes only at the origin. We need their zeros to agree along a whole closed curve.

[↗ Background 04 · Matching](background.en.md#lesson-04)

<a name="folio-02"></a>

## 1.1　From a string to the plane, where did the equation come from?

If this is your first scattering problem, unpack the symbols in Section 1. Let $`P(X,t)`$ be the pressure relative to equilibrium. The linear model for sound in a homogeneous medium is

```math
\partial_t^2P=c^2\Delta P,\qquad
 \Delta=\partial_{X_1}^2+\partial_{X_2}^2.
```

Here $`c`$ is the speed of sound. The left side measures curvature in time. The right side adds the spatial curvatures in two perpendicular directions, scaled by $`c^2`$. Try $`P=\cos(kX_1-\omega t)`$. The left side gives $`-\omega^2P`$ and the right side gives $`-c^2 k^2P`$. They agree for $`k=\omega/c`$. A crest travels along $`X_1=ct`$. That fixes our sign convention for a wave moving to the right.

At fixed frequency we can store two real functions. Write $`U=A+iB`$. Then

```math
\mathrm{Re}\,[Ue^{-i\omega t}]
 =A\cos(\omega t)+B\sin(\omega t).
```

Insert this in the wave equation and compare the cosine and sine coefficients. This gives $`\Delta A+k^2A=0`$ and $`\Delta B+k^2B=0`$. Together they are the **Helmholtz equation**. The 1 in Section 1 comes from measuring length in units of $`1/k`$ and choosing the first axis along the incident direction. Apply this coordinate change to both objects together.

Why does a single complex zero express the wall condition? A sound-soft wall requires the pressure change to vanish for all $`t`$. Take $`t=0`$ and $`t=\pi/(2\omega)`$ to get $`A=B=0`$. This is the homogeneous Dirichlet boundary condition. Setting the normal derivative to zero would give another problem.

**One more choice is missing.** Many functions satisfy the equation outside a circle with zero boundary values. Add another wave coming from far away together with its own scattered correction and we have another solution. We need a mathematical condition that prevents precisely this change of experiment.

[↗ Background 02 · Phase](background.en.md#lesson-02)

<a name="folio-03"></a>

## 1.2　One derivative distinguishes incoming from outgoing

Normalise $`k=1`$. Compare $`w_+(r)=r^{-1/2}e^{ir}`$ and $`w_-(r)=r^{-1/2}e^{-ir}`$. These model the leading terms at large distances. Both decay in magnitude. Restore the time factor. A fixed phase of the first satisfies $`r-t=\mathrm{const}`$ and moves outwards. The second satisfies $`-r-t=\mathrm{const}`$ and moves inwards.

Which operator cancels just the main oscillation of the first? Since $`(e^{ir})'=ie^{ir}`$, try $`\partial_r-i`$.

```math
\sqrt r(\partial_r-i)w_+
 =-\frac{e^{ir}}{2r},\qquad
 \sqrt r(\partial_r-i)w_-
 =\left(-2i-\frac1{2r}\right)e^{-ir}.
```

The first tends to zero. The magnitude of the second tends to 2. Requiring $`\sqrt r(\partial_r-i)s\to0`$ uniformly in angle gives the Sommerfeld radiation condition used here. The test applies to **$`s`$** after subtracting the prescribed $`p`$ from the total wave. We want $`p`$ to come in from far away.

The far field $`F(\omega)`$ is the limit of $`\sqrt r e^{-ir}s(r\omega)`$ in direction $`\omega`$. It varies with the viewing direction. The incident direction $`d`$ stays fixed. Confusing the two angles can quietly turn the problem into one involving many illuminations.

Now check the filling argument. The exterior $`E_{B\cup H}`$ of the smaller configuration contains the exterior $`E_{B\cup O}`$ of the larger one. Restrict the first solution to the latter domain.

1. Every open ball that remains still carries a solution of the same equation.
2. The common disks retain zero trace. The new boundary $`\partial O`$ has zero trace by design.
3. Beyond a circle enclosing everything we keep the very same scattered function. The radiation condition survives with it.

That supplies a valid solution for the larger configuration. Uniqueness of the forward problem identifies it with the actual solution. This direction of the argument suffices for the counterexample. We never need to deduce field equality from equality of far fields.

[↗ Background 03 · Far fields](background.en.md#lesson-03)

<a name="folio-04"></a>

## 1.3　Why do circles invite Fourier series?

Fix the distance $`r`$ from the origin. Around the circle the complex reading $`f(\theta)`$ is $`2\pi`$-periodic. To find the part that turns $`m`$ times, turn backwards by $`m\theta`$ at every point and average.

```math
f_m=\frac1{2\pi}\int_0^{2\pi}f(\theta)e^{-im\theta}\,d\theta .
```

Substitute $`f=e^{in\theta}`$. If $`n=m`$, the integrand is 1. Otherwise the primitive $`e^{i(n-m)\theta}/(i(n-m))`$ has equal values at the endpoints. The integral is zero. This is orthogonality. A dot product used to read off a vector component along an axis. Now an integral reads off the coefficient of a pattern in a function.

Try $`f=3\cos2\theta-2\sin2\theta`$. Euler’s formula gives

```math
f=(3/2+i)e^{2i\theta}+(3/2-i)e^{-2i\theta}.
```

There are two lessons here. A real function can have complex coefficients. Also, $`f_{-2}=\overline{f_2}`$. Conjugate the defining integral. Whenever $`\bar f=f`$, it gives $`f_{-n}=\overline{f_n}`$. Later a displacement of the wall must satisfy this constraint. A complex error in the wave can have a positive harmonic with no corresponding negative one.

Why does the equation like this decomposition? Differentiate twice in angle. We get $`\partial_\theta^2e^{im\theta}=-m^2e^{im\theta}`$. Differentiation changes the coefficient without producing any other frequency. If the other coefficients depend only on radius, each term can be solved separately.

On a unit circle one radian corresponds to a unit arc. At radius $`r`$ the arc is $`r`$ times as long. Differentiation along the arc divides by $`r`$, twice divides by $`r^2`$. This explains the $`-m^2/r^2`$ in the next calculation.

[↗ Background 05 · Fourier modes](background.en.md#lesson-05)

<a name="folio-05"></a>

## 1.4　How much does a big O promise?

Section 1 retained just a leading term at infinity. Section 3 will be responsible for errors on two entire walls. To know what can be discarded, translate a few abbreviations into inequalities.

As $`r\to\infty`$, the statement $`E=O(r^{-1/2})`$ means there are finite constants $`C,r_0`$ with $`|E|\le C/\sqrt r`$ for all $`r\ge r_0`$. The statement $`E=o(1)`$ means that however small $`\epsilon>0`$ is, we can find a threshold after which the modulus stays below $`\epsilon`$. It promises no particular rate. Writing $`f\sim g`$ means the ratio tends to 1, so watch where the denominator can vanish.

The next two statements differ only in their constants. If the left holds for each fixed $`n=1,2,\ldots`$, can we deduce the right?

```math
E_n(r)=O_n(r^{-1/2}),
 \qquad
 \sup_n |E_n(r)|=O(r^{-1/2}).
```

Take $`E_n(r)=\min(1,n/\sqrt r)`$. With $`n`$ fixed, $`C=n`$ works. Fix $`r`$ first and we can always pick an $`n`$ large enough to get 1. The subscript reminds us what a constant can depend on. We will meet two Hankel estimates. One fixes the order $`n`$ and increases distance $`r`$. The other fixes a radius and increases the ripple count $`n`$. They cannot be interchanged.

Try a problem closer to the proof. We want to choose $`M`$ and then $`N`$ so that

```math
\frac1M+\frac{M^3}{N^{1/6}}<0.02 .
```

Take $`M=200`$. Choosing $`N>(100M^3)^6`$ makes the left side smaller than 0.015. Now try $`M=N^{1/6}`$. Both grow, yet the second term diverges. The power $`M^3`$ belongs to this example. The paper gives a constant depending on $`M`$. Section 12 chooses strength first and disk count second to avoid precisely this mistake.

[↗ Background 03 · Far fields](background.en.md#lesson-03)

<a name="folio-06"></a>

## 1.5　What does it mean to read a field on a boundary?

We said that filling the outer curve lets us keep the solution outside it. Let us draw the boundary of that statement. For the open disk $`D=\{r<2\}`$, the closure $`\overline D`$ includes the circle. The exterior $`E_D=\mathbb R^2\setminus\overline D`$ contains only points with $`r>2`$. The field lives in $`E_D`$. So what does a zero reading at $`r=2`$ even mean?

Choose $`Y=(2\cos\theta,2\sin\theta)`$ and let $`\nu=(\cos\theta,\sin\theta)`$. Approach the circle through the air. For a smooth field we can write

```math
U^+(Y)=\lim_{h\downarrow0}U(Y+h\nu),\qquad
 \partial_\nu^+ U(Y)=\lim_{h\downarrow0}
 \frac{U(Y+h\nu)-U^+(Y)}h .
```

The first number is the exterior **trace**. The second measures how fast the reading initially changes as we walk along the normal. The superscript records the side of approach. Reversing the chosen normal changes the sign of the normal component of a fixed gradient. For the exercise $`U=(r-2)\cos\theta`$, the trace is zero everywhere but the normal derivative is $`\cos\theta`$. We are practising the definitions, with no wave equation imposed.

Real walls may bend. Parametrise a closed curve by $`X(\theta)`$. Regular means that $`X'`$ never vanishes. Real analytic means that locally each coordinate is given by a convergent power series. If one trip around the curve visits no point twice except at the start and finish, we have a Jordan curve. The bounded interior is what we can fill. Later we add small ripples to a radius and must preserve these properties.

**If the object has several pieces, is the exterior also disconnected?** Draw two disjoint closed disks. A point between them can still reach infinity by walking around them. The same works for finitely many smooth Jordan domains with disjoint closures. Detour along a thin outer collar of each component that blocks the route. Filling the gap between components would change the boundary conditions.

Later we meet derivatives defined in a square-integrable sense. The trace there is defined by continuity from smooth functions. [Section 6.1 of the proof guide](proof.en.md) uses angular modes to explain the cost of half a derivative at a boundary.

[↗ Background 04 · Matching](background.en.md#lesson-04)

<a name="folio-07"></a>

## 2　Find a starting shape that we can change

Try $`U(r,\theta)=u_m(r)e^{im\theta}`$. In polar coordinates $`\Delta=\partial_r^2+r^{-1}\partial_r+r^{-2}\partial_\theta^2`$. Substitution gives the radial equation

```math
r^2u_m''+ru_m'+(r^2-m^2)u_m=0.
```

We need to distinguish two solutions. For regularity at the origin use the Bessel function $`J_{|m|}`$ of the first kind. For an outgoing wave use the Hankel function $`H_{|m|}=J_{|m|}+iY_{|m|}`$ of the first kind. At large distances the latter looks like a constant times $`r^{-1/2}e^{ir}`$. The [Wronskian](https://dlmf.nist.gov/10.5.E2) of $`J_m,Y_m`$ is $`2/(\pi r)`$, so $`H_m`$ has no positive real zero.

That distinction gives us a calculator. To send a boundary value $`A_m e^{im\theta}`$ on $`r=a`$ out to $`r=b`$ by an outgoing wave, simply multiply it by

```math
R_{|m|}=\frac{H_{|m|}(b)}{H_{|m|}(a)}.
```

Choose $`v_0=J_1(r)e^{i\theta}`$ and let $`a,b`$ be the first two positive zeros of $`J_1`$. They are simple. Vanishing of both value and derivative at a positive point would make the solution of the radial initial value problem identically zero.

![The first two positive zeros of the Bessel function of the first kind of order one bound the reference shell. This graph shows the radial factor of the local reference mode.](figures/radial.en.png)

*The first two positive zeros of the Bessel function of the first kind of order one bound the reference shell. This graph shows the radial factor of the local reference mode.*

The inner boundary condition is already satisfied, the scattered correction vanishes, and the outer circle is quiet too. Think of $`v_0`$ for now as a background near the centre. The actual incoming wave $`p`$ has modulus 1 everywhere. Starting in Section 9 we will work out how to get close to this background while keeping $`p`$.

**Make a prediction.** $`J_0`$ also has plenty of circular zeros. Why bother with $`e^{i\theta}`$? Two integers in Section 3 will give us a reason.

[↗ Background 06 · Eigenvalues](background.en.md#lesson-06)

<a name="folio-08"></a>

## 2.1　Can we find Bessel functions without a table?

Write the radial part as $`r^{-1}(ru')'`$. The outside factor $`1/r`$ comes from the area of a thin annulus, the inside $`r`$ from the length through which the flux passes. Multiply by $`r^2`$ and use $`r^2u''+ru'=(r\partial_r)^2u`$. The equation in Section 2 becomes

```math
\big[(r\partial_r)^2-m^2\big]u=-r^2u.
```

This invites a power series. On the left, a power $`r^\nu`$ simply acquires the factor $`\nu^2-m^2`$. The right side raises the power by 2. The first nonzero term must therefore have $`\nu^2=m^2`$. For regularity at the origin choose $`\nu=j=|m|`$. Try

```math
u=r^j(c_0+c_1r^2+c_2r^4+\cdots).
```

Read off the coefficient of $`r^{j+2l}`$. The left gives $`((j+2l)^2-j^2)c_l`$. The right gives $`-c_{l-1}`$. Factor the difference of squares to obtain

```math
c_l=-\frac{c_{l-1}}{4l(j+l)},\qquad
 J_j(r)=\sum_{l=0}^\infty\frac{(-1)^l(r/2)^{j+2l}}{l!(j+l)!}.
```

The series uses the [standard normalisation](https://dlmf.nist.gov/10.2.E2) $`c_0=1/(2^j j!)`$. The ratio of successive absolute terms is $`r^2/(4l(j+l))`$, which tends to zero, so it works at any fixed radius.

Check the table in the high-school reader. Put $`j=1,r=2`$. Start at 1 and multiply by $`-1/2,-1/6,-1/12,\ldots`$. Or differentiate the $`j=0`$ series. Start with $`l=1`$ and reindex by $`l-1`$ to get $`J_0'=-J_1`$. That sign will matter when we turn a circular average into the target wave in Section 9.

Does $`v_0`$ have an ambiguous angle at the origin? We have $`re^{i\theta}=X_1+iX_2`$. The remaining series contains only $`r^2=X_1^2+X_2^2`$. The product is real analytic even there.

[↗ Background 07 · Bessel waves](background.en.md#lesson-07)

<a name="folio-09"></a>

## 2.2　Why does the same equation need a Hankel function?

A second-order equation usually has two independent solutions. $`J_j`$ passes through the origin. The other standard real solution $`Y_j`$ is singular there. Outside a disk that singularity lies inside the object, so we can initially keep both solutions. The behaviour at infinity selects a combination.

Write $`\chi=r-j\pi/2-\pi/4`$. The [large-radius formula at fixed order](https://dlmf.nist.gov/10.17.E5) gives

```math
J_j(r)=\sqrt{2/(\pi r)}\cos\chi+O(r^{-3/2}),\qquad
 Y_j(r)=\sqrt{2/(\pi r)}\sin\chi+O(r^{-3/2}).
```

Here the notation means that the difference in each formula is $`O(r^{-3/2})`$. We do not divide near the zeros of the cosine or sine. The leading term of $`J_j+iY_j`$ contains $`e^{i\chi}`$, while $`J_j-iY_j`$ gives $`e^{-i\chi}`$. Section 1.2 tells us which travels outwards. We need the first combination.

May we divide by its value at $`a`$? For two real solutions $`u,v`$ put $`W=uv'-u'v`$. Differentiate, cancel the middle terms and use the radial equation.

```math
W'=uv''-u''v=-W/r,\qquad (rW)'=0 .
```

One constant remains. For the standard pair $`rW=2/\pi`$. If $`H_j(a)=0`$, both real solutions vanish at $`a`$, giving $`W(a)=0`$, a contradiction. To cancel $`A e^{im\theta}`$ at $`r=a`$, write an outgoing trial field $`D H_j(r)e^{im\theta}`$. Determine $`D`$ from $`D H_j(a)=-A`$. The coefficient when it reaches the outer circle is exactly $`-A R_j`$.

Keep this division separate from interior resonance. We chose the inner circle precisely because $`J_1(a)=0`$. We need to divide by $`H_1(a)`$. The exterior calculation allows both facts to hold at once.

[↗ Background 07 · Bessel waves](background.en.md#lesson-07)

<a name="folio-10"></a>

## 2.3　Why is the field unique for a given object and incident wave?

Section 1.2 used forward uniqueness. With the expansion outside a circle we can see why it holds. We compare two solutions for **the same** obstacle. Inside the circle there may be any finite number of components.

Subtract the solutions and call the difference $`w`$. The incident waves cancel. Thus $`w`$ itself is outgoing and vanishes on every physical wall. Enclose the object in a circle of radius $`R_0`$. Call the air truncated at that circle $`\Omega`$. Multiply $`\Delta w=-w`$ by $`\bar w`$ and integrate by parts. On the true walls $`\bar w=0`$, giving

```math
\int_{|X|=R_0}\bar w\partial_r w\,ds
 =\int_\Omega(|\nabla w|^2-|w|^2)\,dX .
```

The right side is real. On the left use the outgoing expansion $`w=\sum_m c_m H_{|m|}(r)e^{im\theta}`$. Equal orders pair and cross terms vanish by orthogonality. Taking imaginary parts brings back the Wronskian we just computed.

```math
\mathrm{Im}(\overline H_j H_j')=J_jY_j'-J_j'Y_j=\frac{2}{\pi R_0},
 \qquad 0=2\pi R_0\sum_m |c_m|^2\frac{2}{\pi R_0}
 =4\sum_m |c_m|^2 .
```

A whole layer of air surrounds this circle. Smoothness lets us truncate the angular series of the value and its radial derivative first, then pass to the limit in mean square. Hence all $`c_m`$ vanish and $`w`$ is zero outside the circle.

One step remains. Constant-coefficient Helmholtz solutions are real analytic in the interior, with a convergent power series near every point. Cover a path in the air by overlapping small balls of convergence. When the function vanishes on one ball, all derivatives vanish in the overlap, so zero propagates to the next. Connectivity of the exterior makes every point accessible.

This explains why exterior uniqueness can coexist with an interior resonance. Closing the outer circle with a zero wall would remove the strictly outgoing flux from the argument.

[↗ Background 03 · Far fields](background.en.md#lesson-03)

<a name="folio-11"></a>

## 3　How can a real ripple control a complex error?

Perturb the background to $`v_0+\varepsilon w`$. To first order write the curves as $`r=a+\varepsilon f(\theta)`$ and $`r=b+\varepsilon g(\theta)`$. Here $`f,g`$ are real **absolute displacements per unit perturbation**. The relative displacements in equation (5) of the paper are $`h=f/a,\ l=g/b`$. We will use $`\gamma`$ for the parametrizing function called $`g`$ there.

Keep the circles fixed for now. Write $`s_0[w]`$ for the outgoing solution that cancels $`w`$ on the inner circle. Rotate the outer error back into the reference arrow's coordinates at each angle and divide by a nonzero real number.

```math
E(\theta)=\frac{e^{-i\theta}}{J_1'(b)}\,(w+s_0[w])(b,\theta).
```

Moving the outer line changes only where we measure the field. Taylor expansion gives a contribution $`g`$. Moving the inner wall adds the boundary value $`J_1'(a)f e^{i\theta}`$, which must be cancelled by an outgoing wave with the opposite boundary value. The base scattered field vanishes, so moving its evaluation point adds no further first-order term.

Expand $`f=\sum f_n e^{in\theta}`$. Multiplication by $`e^{i\theta}`$ sends the $`n`$-th mode out at order $`1+n`$. On arrival we multiply by $`e^{-i\theta}`$. With $`C=J_1'(a)/J_1'(b)`$, cancellation of the first-order term in the normalized outer residual requires

```math
E_n+g_n-C R_{|1+n|}f_n=0.
```

Take $`n>0`$. The negative coefficients of the real functions $`f,g`$ are the conjugates of the positive ones. This generally fails for $`E`$. Conjugate the negative-frequency equation and pair it with the positive one.

```math
\begin{aligned}
 g_n-C R_{n+1}f_n&=-E_n,\\
 g_n-C\overline{R_{n-1}}f_n&=-\overline{E_{-n}}.
 \end{aligned}
```

Subtract to eliminate the motion of the outer line. For $`E=A+iB`$ with $`A,B`$ real, $`E_n-\overline{E_{-n}}=2iB_n`$. Thus

```math
f_n=\frac{2iB_n}{C(R_{n+1}-\overline{R_{n-1}})},\qquad
 g_n=C R_{n+1}f_n-E_n .
```

The inner wall first corrects the imaginary part that the outer line alone cannot reach. The outer line can then deal with what is left in the real part. We now know where $`n+1`$ and $`n-1`$ came from.

[↗ Background 05 · Fourier modes](background.en.md#lesson-05)

<a name="folio-12"></a>

## 3.1　What exactly do we differentiate when a wall moves?

Check the signs in Section 3. Write $`U_\varepsilon`$ for the total field with a moving inner wall. Its boundary condition is $`U_\varepsilon(a+\varepsilon f(\theta),\theta)=0`$. The parameter occurs twice. It changes the field and moves the point where we read it.

Separate these effects in a calculus example. Put $`L(t,x)=x^2+tx`$. Along $`x=3+2t`$, direct substitution gives $`L(t,3+2t)=9+15t+6t^2`$. At $`t=0`$, the derivative 15 comes from $`\partial_tL=3`$ and $`2\partial_xL=12`$.

The boundary calculation has the same two terms. Let a dot denote the field variation at a fixed spatial point. At the base $`U_0=v_0`$, we get

```math
\dot U(a,\theta)+f(\theta)\partial_r v_0(a,\theta)=0 .
```

On the outer circle we have no guarantee of zero trace yet. The rate measured along the pencil line is

```math
\dot U(b,\theta)+g(\theta)\partial_r v_0(b,\theta).
```

Insert $`\dot U=w+s_0[w]+s_f`$. The first two terms already cancel on the inner circle. Only the motion remains for $`s_f`$, so $`s_f(a,\theta)=-J'_1(a)f(\theta)e^{i\theta}`$. The minus sign keeps the total zero on the inner wall. The outer displacement enters the reading directly and gives the plus sign on $`g`$.

**Where did tangential motion go?** Sliding along the wall introduces a multiple of $`\partial_\theta v_0`$. On either reference circle the trace is the constant zero, so this derivative vanishes. The coordinates in Section 7 may therefore include tangential motion.

The chain rule explains the shape derivative here. After a change some old points lie inside the new obstacle. We cannot assume that the field is defined there. A rigorous argument first pulls each exterior back to a fixed domain, differentiates, then subtracts the effect of moving the point of evaluation. [Sections 2 and 3 of the proof guide](proof.en.md) give the details.

[↗ Background 09 · Moving points](background.en.md#lesson-09)

<a name="folio-13"></a>

## 3.2　Why do two complex equations give two real curves?

Count the unknowns first. A real ripple of order $`n`$ is $`A\cos(n\theta)+B\sin(n\theta)`$. In complex exponentials the positive coefficient is $`(A-iB)/2`$, the negative one $`(A+iB)/2`$. One real wall supplies two real controls at $`n>0`$. Two walls supply four.

The error on the outer circle is complex. Even just the coefficients at $`n,-n`$ give four independent real quantities to cancel. **The count agrees.** We still have to check that the four controls can act independently.

Write the positive and negative equations from Section 3. Conjugate the entire negative equation to put the unknowns in the same columns. The number $`C`$ is real. The factor $`R_{n-1}`$ is generally complex, so it must also be conjugated. Subtract the second row from the first.

```math
-C(R_{n+1}-\overline{R_{n-1}})f_n
 =-E_n+\overline{E_{-n}}.
```

To see what remains, write $`E=A+iB`$ with two real functions. Here $`A,B`$ are now readings that vary with angle. Thus

```math
E_n=A_n+iB_n,\qquad
 \overline{E_{-n}}=A_n-iB_n .
```

The subtraction eliminates $`A_n`$. That is why the inner wall is assigned the second reading. Solve for $`f_n`$, recover $`g_n`$ in the first row and set $`f_{-n}=\bar f_n,\ g_{-n}=\bar g_n`$. The term we reconstruct is

```math
f_ne^{in\theta}+\bar f_n e^{-in\theta}
 =2\mathrm{Re}(f_n)\cos n\theta-2\mathrm{Im}(f_n)\sin n\theta .
```

Check an extreme case. If $`E`$ is real, then $`B_n=0`$. With a nonzero denominator we get $`f_n=0,\ g_n=-E_n`$. Just changing the radial position of the measurement suffices. It is the complex error that forces us to change the inner object.

[↗ Background 10 · Two controls](background.en.md#lesson-10)

<a name="folio-14"></a>

## 4　Reduce a third harmonic to a second-order error

Take $`w=J_3(r)e^{3i\theta}`$. A quick check before we start. With the circles fixed, is the error $`e^{2i\theta}J_3(b)/J_1'(b)`$? A term is missing. The inner circle has $`J_3(a)\ne0`$. To cancel it there we first have to send out $`-J_3(a)H_3(r)e^{3i\theta}/H_3(a)`$.

Only mode 2 survives in $`E`$, so $`E_{-2}=0`$ and

```math
E_2=\frac{J_3(b)-R_3J_3(a)}{J_1'(b)}
 \approx 0.240392-0.418697i .
```

![The ripple is exaggerated. At right each harmonic has unit amplitude over one turn, with its real and imaginary parts shown separately. The last column gives the transfer magnitudes.](figures/split.en.png)

*The ripple is exaggerated. At right each harmonic has unit amplitude over one turn, with its real and imaginary parts shown separately. The last column gives the transfer magnitudes.*

Numerically $`C\approx-1.342014`$, $`R_1\approx-0.732968`$, $`R_3\approx-0.578570+0.298865i`$. Use the second row to get $`g_2=C\overline{R_1}f_2`$, then substitute into the first. You should find

```math
f_2\approx0.579594+0.898787i,\qquad
 g_2\approx0.570119+0.884094i.
```

The actual displacement is real. Combine the two frequencies as $`2\mathrm{Re}(f_2e^{2i\theta})`$. The instructions for moving the curves become

```math
\begin{aligned}
 f(\theta)&\approx1.159188\cos2\theta-1.797573\sin2\theta,\\
 g(\theta)&\approx1.140239\cos2\theta-1.768189\sin2\theta.
 \end{aligned}
```

Check the signs at $`\theta=\pi/4`$. For $`\varepsilon=0.01`$, the two curves move inwards by about $`0.01798`$ and $`0.01768`$. At $`\theta=0`$ they both move outwards. Merely resizing two circles would miss this solution.

[↗ Background 09 · Moving points](background.en.md#lesson-09)

<a name="folio-15"></a>

## 5　Use your curves to solve the original equation again

So far we have cancelled only the linear term. To test that calculation, solve the scattering problem again at the moved inner wall and measure the result on the moved outer line. Use outgoing functions $`H_{|m|}(r)e^{im\theta}/H_{|m|}(a)`$, with $`-18\le m\le18`$. Fit by complex least squares at 113 equally spaced inner angles. Test at 3,072 other angles. We measure the total field amplitude without dividing by $`J_1'(b)`$.

![Radial displacements per unit perturbation at left. At right the perturbation doubles at each step. A 37-mode outgoing solve is sampled at 3,072 angles. Both plot axes are logarithmic.](figures/correction.en.png)

*Radial displacements per unit perturbation at left. At right the perturbation doubles at each step. A 37-mode outgoing solve is sampled at 3,072 angles. Both plot axes are logarithmic.*

| Perturbation | Original circle | Moved line | Moved value / $`\varepsilon^2`$ |
|---|---|---|---|
| 0.020 | 0.002898 | 0.00015233 | 0.381 |
| 0.010 | 0.001449 | 0.00003777 | 0.378 |
| 0.005 | 0.000724 | 0.00000940 | 0.376 |

The last column begins to level out, as expected after cancelling a linear term and leaving a quadratic one. Truncation orders 12 and 24 give the same figures to the displayed precision. The original-circle column needs no fit. Its exact formula is $`\varepsilon|J_3(b)-R_3J_3(a)|`$.

**There is a long way to go.** Once the walls leave the circles, the angular modes interact. One successful correction guarantees neither a next step nor an admissible limiting shape. Three questions stand between this calculation and the theorem. Does the denominator in Section 3 ever vanish? What stops small denominators from amplifying errors? And what about the average we have yet to handle?

You can repeat the experiment with the [figure code](../tools/plates.py). It solves just this perturbation problem. We have yet to place a single small disk.

[↗ Background 09 · Moving points](background.en.md#lesson-09)

<a name="folio-16"></a>

## 5.1　Why fit at 113 points and check at 3,072?

Turn the experiment of Section 5 back into linear algebra. It solves again on the deformed inner wall. Write $`H_j=H_j^{(1)}`$, $`v=v_0+\varepsilon w`$ and take fitting points $`(r_l,\theta_l)`$, where $`r_l=a+\varepsilon f(\theta_l)`$. We want the outgoing coefficients $`c_m`$. At each point the scattered wave must cancel the incident wave.

```math
A_{lm}=\frac{H_{|m|}(r_l)}{H_{|m|}(a)}e^{im\theta_l},
 \qquad d_l=-v(r_l,\theta_l),\qquad
 \min_c\sum_l|(Ac)_l-d_l|^2 .
```

Each column gives an outgoing wave and each row describes one point on the wall. The denominator sets a scale for the column so that high-order Hankel values do not overwhelm the computation. Orders $`-18`$ through 18 give 37 complex coefficients. With 113 rows many points influence the answer simultaneously. Least squares projects the vector $`d`$ orthogonally onto the column space. It does not force exact equality in each row.

What could a check on the fitting points miss? The function $`\sin(113\theta)`$ vanishes at all 113 equally spaced points yet reaches 1 between them. Use 3,072 angles shifted by three eighths of a new grid step. With the very same $`c_m`$, check the inner trace and evaluate on the new outer line

```math
\max_l\left|v(b+\varepsilon g(\theta_l),\theta_l)
  +\sum_m c_m\frac{H_{|m|}(b+\varepsilon g(\theta_l))}{H_{|m|}(a)}
       e^{im\theta_l}\right| .
```

Another ratio can catch coding errors. If a first-order error remains, halving the perturbation should roughly halve the error. With a quadratic leading error it should drop to a quarter. The first two corrected entries in the table have ratio about 4.03. Changing the truncation is a separate test. Finite sampling still gives no proof of a supremum bound over the circle, so we must leave the matrix experiment behind.

[↗ Background 05 · Fourier modes](background.en.md#lesson-05)

<a name="folio-17"></a>

## 5.2　Why bring probability into a comparison of amplitudes?

We need to compare $`|R_3|`$ with $`|R_1|`$, and every other pair as well. The numbers in Section 4 differ, but if one comparison ended in a tie we would need another argument. Warm up with a two-point model.

Two batches pass through a filter. The first retains 80%, the second only 20%. For equal batch sizes the overall fraction is 50%. Triple just the second batch. The new fraction is $`(0.8+3\times0.2)/4=0.35`$. Even without knowing 0.8 and 0.2 you would know that increasing the weight of the batch with a lower retention rate lowers the average.

Replace the two batches by many. Batch $`l`$ has initial proportion $`p_l>0`$ with total 1. Its retention rate is $`D_l`$. Give it an additional weight $`W_l>0`$. Subtract the old average from the new one and put over a common denominator.

```math
\frac{\sum_l p_lD_lW_l-(\sum_l p_lD_l)(\sum_jp_jW_j)}
 {\sum_l p_lW_l}.
```

The numerator is called a **covariance**. To see its sign multiply the first term by $`1=\sum_jp_j`$, interchange $`l,j`$, then average the two versions. The numerator becomes

```math
\tfrac12\sum_{l,j}p_lp_j(D_l-D_j)(W_l-W_j).
```

If $`D`$ strictly decreases while $`W`$ strictly increases, every term with distinct indices is negative. This is much stronger than separately bounding two complicated lists of numbers. Even an arbitrarily small difference has a strict sign.

Nicholson’s formula in Section 6 writes $`|R_j|^2`$ as a continuous version of this average. The variable $`t`$ labels the batches. The numerator and denominator each have a factor for radius and a factor for order. This separation makes the argument work.

[↗ Background 11 · Covariance](background.en.md#lesson-11)

<a name="folio-18"></a>

## 5.3　Why square before averaging a ripple?

We know how to split readings around a circle into coefficients. Now reverse the question. What should we measure if **making the coefficients small together should move the whole curve only a little**?

Take the two-term function $`f(\theta)=3+4e^{2i\theta}`$. Its length is 7 due east and only 1 due north. Averaging the length is awkward. Averaging its square is easy.

```math
|3+4e^{2i\theta}|^2=25+24\cos(2\theta),\qquad
 \int|f|^2\,dm=3^2+4^2=25.
```

Here $`dm=d\theta/(2\pi)`$. With any finite sum, expanding $`|f|^2`$ produces terms $`f_n\bar f_m e^{i(n-m)\theta}`$. Orthogonality from Section 1.3 removes every term with $`n\ne m`$. The Euclidean length of the coefficient vector is the root mean square of the function. For square-integrable functions this persists by convergence of Fourier partial sums in $`L^2`$. It is called Parseval's identity.

What if a single point on the wall sticks far out? Take $`g_N=N^{-1}\sum_{n=1}^N\cos n\theta`$. At $`\theta=0`$ it is always 1, yet its root mean square is $`1/\sqrt{2N}`$. Ordinary $`L^2`$ control falls short for a physical boundary.

**Add one derivative.** Multiply and divide each term by the same number and use Cauchy–Schwarz.

```math
\sup_\theta|f(\theta)|\le\sum_n|f_n|
 \le\left(\sum_n\frac1{1+n^2}\right)^{1/2}
    \left(\sum_n(1+n^2)|f_n|^2\right)^{1/2}.
```

The first factor is fixed. The second squared is the sum of the mean squares of $`f`$ and $`f'`$. To keep the tangent close as well, apply the same estimate to $`f'`$. This is where the polynomial weights in Section 6.1 come from. First we need to understand the propagation factors themselves.

[↗ Background 12 · Norms](background.en.md#lesson-12)

<a name="folio-19"></a>

## 6　Every equation may be soluble and the series still diverge

We need $`|R_{j+1}|<|R_j|`$. Take [Nicholson's integral](https://dlmf.nist.gov/10.9.E30) as a known identity.

```math
|H_j(x)|^2=\frac8{\pi^2}\int_0^\infty K_0(2x\sinh t)\cosh(2jt)\,dt .
```

Normalize the denominator to a probability density proportional to $`K_0(2a\sinh t)\cosh(2jt)`$. Then $`|R_j|^2`$ is the mean of $`D(t)=K_0(2b\sinh t)/K_0(2a\sinh t)`$.

The next order multiplies the density by $`W(t)=\cosh(2(j+1)t)/\cosh(2jt)`$ and normalizes again. Logarithmic differentiation shows that $`W`$ strictly increases.

Why does $`D`$ decrease? The [modified Bessel integral](https://dlmf.nist.gov/10.32.E9) gives $`-K_0'=K_1>K_0>0`$. Put $`q=-xK_0'/K_0`$. Substituting $`x^2K_0''+xK_0'-x^2K_0=0`$ gives $`q'=(q^2-x^2)/x>0`$. So the derivative of $`\log D`$ with respect to $`\log(\sinh t)`$ is $`q(2a\sinh t)-q(2b\sinh t)<0`$.

Draw $`T,S`$ independently from the original density. Expand the right side.

```math
2\big(\mathbb E[DW]-\mathbb E[D]\mathbb E[W]\big)
 =\mathbb E[(D(T)-D(S))(W(T)-W(S))]<0 .
```

One function decreases and one increases. Divide by the positive $`\mathbb E[W]`$ to get the strict comparison. Even the magnitudes of the two transfer factors differ.

Here is the bad news. At fixed radius the [large-order asymptotic](https://dlmf.nist.gov/10.19.E2) gives $`H_j(r)\sim-i(j-1)!(2/r)^j/\pi`$. Thus $`R_j\sim(a/b)^j`$. With $`L=\log(b/a)\approx0.60482`$,

```math
e^{nL}(R_{n+1}-\overline{R_{n-1}})\longrightarrow e^{-L}-e^L\ne0 .
```

![The same gap before and after weighting, on different logarithmic vertical scales. The first 100 modes are computed. The dashed line is the analytic limit.](figures/ratios.en.png)

*The same gap before and after weighting, on different logarithmic vertical scales. The first 100 modes are computed. The dashed line is the analytic limit.*

Our denominator is on the scale of $`e^{-nL}`$, about $`5.4\times10^{-27}`$ at mode 100. An error decaying like $`e^{-nL/2}`$ could demand a displacement growing like $`e^{nL/2}`$. Even a continuous function cannot have such coefficients. We need to recover the entire width $`L`$ from the equation.

[↗ Background 14 · Strip width](background.en.md#lesson-14)

<a name="folio-20"></a>

## 6.1　What ruler does this inverse problem need?

Section 3 roughly multiplies an outer error at order $`n`$ by $`e^{nL}`$ to recover an inner displacement. What if we measure the error by an ordinary sum of squares?

Keep just coefficient $`N`$ and set it to $`e^{-NL/2}`$. Set all the others to zero. This sequence of inputs goes to zero in the ordinary square norm. The corresponding size at the inner wall grows without bound. This is an **unbounded inverse**. We can solve each particular problem and still have no guarantee that a small error gives a small displacement.

Change the ruler. Write $`\langle n\rangle=(1+n^2)^{1/2}`$ and define two norms.

```math
\|h\|_{s}^2=\sum_n\langle n\rangle^{2s}|h_n|^2,\qquad
 \|E\|_{s,L}^2=\sum_n\langle n\rangle^{2s}e^{2L|n|}|E_n|^2 .
```

The first is a **Sobolev norm** on the circle. For integer $`s`$, expand the weight by the binomial theorem. By Parseval’s identity, the sum with $`n^{2j}`$ measures the mean square of the $`j`$-th derivative. That explains the extra cost of a highly wrinkled curve.

The second ruler magnifies each coefficient by the factor required for inversion before measuring smoothness. This weighted space is complete. Multiplying each coefficient by its weight identifies the space isometrically with ordinary $`\ell^2`$. When we use a contraction, the limit of the corrections cannot fall outside the space.

**Could we finish by requiring the incident wave to pass the second test?** We need the reading on the outer curve after deformation. Even a very smooth wave measured on a wildly wrinkled curve can produce poor coefficients. We need a way to describe the two curves together that automatically controls the true outer reading.

[↗ Background 12 · Norms](background.en.md#lesson-12)

<a name="folio-21"></a>

## 6.2　Why ask complex analysis to pick the coordinates?

Write a point of the plane as $`z=X_1+iX_2`$. Roll squared paper into a cylinder and map it onto an annulus. The simplest formula is $`z=ae^{x+i\theta}`$. Fix $`x`$ and a full turn traces a circle of radius $`ae^x`$. Fix $`\theta`$ and a step along $`x`$ moves radially.

The map has a geometric advantage. A step along $`x`$ has tangent vector $`z`$. A step along $`\theta`$ has tangent $`iz`$. Multiplication by $`i`$ is a quarter turn. The vectors are perpendicular and equally long. A tiny square still looks like a square.

Replace this map by a holomorphic function $`P(\xi)`$, with $`\xi=x+i\theta`$. To first order, one complex number $`P'(\xi)`$ multiplies every displacement. Hence $`P_x=P',\ P_\theta=iP'`$. Wherever the derivative is nonzero the same geometry holds. The map is **conformal**.

This matters for the equation. Write $`P=(P_1,P_2)`$. Differentiate $`V=U\circ P`$ twice. Add the results in $`x`$ and $`\theta`$.

```math
\Delta V=\sum_{i,j=1}^2 (U_{ij}\circ P)\nabla P_i\cdot\nabla P_j
 +\sum_{i=1}^2(U_i\circ P)\Delta P_i .
```

Both real components of a holomorphic map are harmonic. The second sum vanishes. In the first sum orthogonality kills the mixed terms and each diagonal term has a factor $`|P'|^2`$. Thus $`\Delta V=|P'|^2(\Delta U)\circ P`$. Curved boundaries become straight lines. Only the zero-order term pays the price.

We also need the entire annulus to avoid folding. Express $`P`$ as a perturbation of the original coordinates. In the original annulus two points can be joined by a path of length at most a fixed multiple of their straight distance. Replace a chord through the hole with the shorter arc. A sufficiently small derivative of the perturbation then changes each difference by less than its original size. Two distinct points cannot merge.

[↗ Background 13 · Conformal maps](background.en.md#lesson-13)

<a name="folio-22"></a>

## 7　Why put the outer wall halfway across a larger annulus?

Logarithmic coordinates $`\xi=x+i\theta`$ open the annulus into a cylinder. Draw both walls with one small holomorphic function $`\gamma`$.

```math
P_\gamma(\xi)=ae^\xi(1+\gamma(\xi)),\quad
 0\le x\le 2L,\qquad \gamma(\xi)=\sum_{n\in\mathbb Z}\gamma_n e^{n\xi}.
```

Use $`x=0,L`$ for the two walls. The circle at $`2L`$ helps with the estimate. Require $`\gamma_0`$ real and square-integrable derivatives through order $`s\ge6`$ on both ends. The natural high-frequency coordinates are $`u_n=\overline{\gamma_{-n}}, v_n=e^{2nL}\gamma_n`$ for $`n>0`$.

**Have we tied the two walls together too soon?** Their relative normal displacements $`h,l`$ come from the real parts of $`\gamma`$ at the two locations. Read off the coefficients.

```math
2\binom{h_n}{e^{nL}l_n}
 =\begin{pmatrix}1&e^{-2nL}\\1&1\end{pmatrix}
 \binom{u_n}{v_n}.
```

The determinant is $`1-e^{-2nL}\ge1-e^{-2L}>0`$. We retain independent control of the nonzero frequencies. The price is a weight $`e^{nL}`$ on the outer curve. Multiply both equations in Section 3 by the same weight. The limit in Section 6 gives uniform bounds for the new inverses. Can the actual outer error carry that much weight?

![Left, the available width peaks on the test wall. Right, on a logarithmic vertical scale, losing 0.01 in width costs a factor of nearly 3,000 at mode 800.](figures/band.en.png)

*Left, the available width peaks on the test wall. Right, on a logarithmic vertical scale, losing 0.01 in width costs a factor of nearly 3,000 at mode 800.*

Pull back the total field as $`V=U\circ P_\gamma`$. On the cylinder $`(-\partial_x^2-\partial_\theta^2)V=|P'_\gamma|^2V`$. Its inner trace vanishes. A Green integral between separated curves gives the trace at the far end. On mode $`n\ne0`$ the left side becomes $`-\partial_x^2+n^2`$. Its Green kernel supplies the decay we need.

[↗ Background 13 · Conformal maps](background.en.md#lesson-13)

<a name="folio-23"></a>

## 7.1　From the response at a point to an error across the strip

Two Green functions appear in this story. For a linear equation $`Lu=f`$, put one unit point source at $`y`$. Call the response at $`x`$ by the name $`G(x,y)`$. Add many small sources and we get $`u(x)=\int G(x,y)f(y)\,dy`$. This unit response is a Green function. Change the equation or boundary condition and it changes too.

Start with $`L_n=-\partial_x^2+n^2`$ on a line, $`n\ne0`$. Away from $`y`$ we need $`L_nG=0`$ and decay at both ends. Try

```math
G(x,y)=A e^{-|n||x-y|}.
```

What is $`A`$? Integrate $`L_nG`$ from $`y-\delta`$ to $`y+\delta`$. The point source has mass 1. The integral of $`n^2G`$ tends to zero with $`\delta`$, so the first term gives the difference of derivatives. We need $`G_x(y^-)-G_x(y^+)=1`$. The derivatives are $`|n|A`$ on the left and $`-|n|A`$ on the right. Hence $`A=1/(2|n|)`$.

On $`0<x<T=2L`$ use zero values at both ends. The kernel $`G_n`$ is nonnegative and bounded by $`G`$. For the upper bound look at $`G-G_n`$. The point sources cancel and we have a homogeneous equation with nonnegative endpoint values. At a negative interior minimum we would have $`-u''+n^2u<0`$, a contradiction. Nonnegativity also follows from the explicit formula. Let $`x_<`$ and $`x_>`$ denote the smaller and larger of $`x,y`$. Then

```math
G_n(x,y)=
 \frac{\sinh(|n|x_<)\sinh(|n|(T-x_>))}{|n|\sinh(|n|T)}.
```

For the disks we will use an outgoing point source in the plane. That response oscillates on its way to infinity. Here the kernel decays exponentially with distance, just what we need against the exponential growth of the high-frequency inverse.

[↗ Background 14 · Strip width](background.en.md#lesson-14)

<a name="folio-24"></a>

## 7.2　Why is the width exactly critical?

Let $`d(x)=\min(x,2L-x)`$, the distance to the nearer endpoint. Write $`F_n(y)`$ for the source at order $`n`$ and position $`y`$. To estimate the solution at $`x`$, first weight the source at its own position.

```math
M_n=\sup_y e^{|n|d(y)}|F_n(y)|.
```

Thus $`|F_n(y)|\le M_ne^{-|n|d(y)}`$. Insert the kernel bound from the previous section. Also multiply by the weight $`e^{|n|d(x)}`$ that we **want at the receiving point**.

```math
e^{|n|d(x)}|G_n(x,y)F_n(y)|
 \le \frac{M_n}{2|n|}
 e^{|n|(d(x)-d(y)-|x-y|)}.
```

The triangle inequality gives $`d(x)\le d(y)+|x-y|`$. The exponent is nonpositive. At $`x=L,\ 0\le y\le L`$ it is exactly zero! Replace $`d`$ in the weights by $`1.01d`$ and we would be left with a positive exponent $`0.01|n|(L-y)`$. That is the meaning of “critical” here.

Integrating over a length $`2L`$ gives $`L M_n/|n|`$. Why care about the factor $`1/|n|`$? Because $`F=|P'_\gamma|^2 V`$ contains first derivatives of the map. Differentiating $`e^{in\theta}`$ multiplies it by $`in`$. In the norm of Section 6.1 we lose a whole derivative. The kernel gives it back.

One step is missing. The source $`F`$ contains the unknown $`V`$. Assuming the weighted bound on the source now could beg the question. Use the low modes of the true solution as given inputs, and iterate only for high modes. Which space should we iterate in? We will calculate the contraction factor next.

[↗ Background 14 · Strip width](background.en.md#lesson-14)

<a name="folio-25"></a>

## 7.3　Is this solution the one in the experiment?

Sum the bounds of Section 7.2 using the rule from Section 6.1.

```math
\|V\|_{\mathcal B_s}^2
 =\sum_n\langle n\rangle^{2s}\left(\sup_x e^{|n|d(x)}|V_n(x)|\right)^2.
```

We want to construct the high modes in this demanding norm. Keep the actual modes $`|n|\le K`$ as $`V_<`$. Let $`G_>`$ be the high-mode inverse with zero endpoint data. Lift the known high modes at $`x=2L`$ by a term $`Z_>`$. Its multiplier is $`\sinh(|n|x)/\sinh(2|n|L)\le e^{-|n|(2L-x)}`$, which pays for the weight.

Split $`C_\gamma=|P'_\gamma|^2`$ into $`C_0=a^2e^{2x}`$ and a small perturbation. The unknown high modes $`W`$ solve

```math
W=Z_>+G_>C_\gamma(V_<+W).
```

For circles, $`C_0`$ does not mix angular modes. In the same norm we get $`\|G_>C_0\|\le L\max C_0/(K+1)`$. Choose $`K`$ to make this less than $`1/4`$. The perturbation mixes modes. We control $`C_\gamma-C_0`$ only in $`\mathcal B_{s-1}`$, but $`G_>`$ maps that space back to $`\mathcal B_s`$. Shrink the deformation neighbourhood until this part costs less than $`1/4`$. Together these give a contraction factor below $`1/2`$.

We now have two sets of high modes, one from this iteration and one from the physical scattering solution. Uniqueness in the strong norm cannot yet be applied to the latter. Compare their difference $`D`$ in ordinary $`L^2`$. It satisfies $`D=G_>C_\gamma D`$. On high modes $`-\partial_x^2+n^2`$ is at least $`(K+1)^2`$. Hence $`\|D\|_2\le\|C_\gamma\|_\infty\|D\|_2/(K+1)^2`$. For large $`K`$ this forces $`D=0`$. Continuity of each mode allows us to evaluate at the midpoint.

[↗ Background 08 · Layers](background.en.md#lesson-08)

<a name="folio-26"></a>

## 7.4　Why may we multiply weighted functions?

Our equation contains the product $`C_\gamma V`$. Expand two functions in angle. A term at $`j`$ times one at $`l`$ contributes to $`j+l`$. This is convolution. Let $`U_j,V_l`$ denote the absolute coefficients after applying the exponential weight and taking the supremum over $`x`$. The same coefficients of the product satisfy

```math
\sup_x e^{|n|d(x)} |(UV)_n(x)|
 \le \sum_{j+l=n}U_j V_l .
```

The only ingredient so far is $`|j+l|\le |j|+|l|`$. What about $`\langle n\rangle^s`$? It is bounded by $`C_s(\langle j\rangle^s+\langle l\rangle^s)`$. In each term we therefore need to apply the polynomial weight to only one sequence.

What happens to the other sequence? For $`q>1/2`$, Cauchy–Schwarz gives

```math
\sum_n U_n\le
 \left(\sum_n\langle n\rangle^{-2q}\right)^{1/2}
 \left(\sum_n\langle n\rangle^{2q}U_n^2\right)^{1/2}.
```

The first sum converges. Thus we can sum the absolute values of the sequence with no additional weight. It remains to use $`\|a*b\|_2\le\|a\|_1\|b\|_2`$. Write the convolution as a sum of translates of $`b`$, each multiplied by $`a_j`$. Translation preserves the square norm. Apply the triangle inequality.

This explains the name Banach algebra for $`\mathcal B_q`$. It allows limits and controls multiplication in the same norm. Taking $`q=s-1`$ finishes the small-perturbation estimate of Section 7.3.

At the midpoint $`d(L)=L`$. Thus the actual reading $`V(L,\theta)`$ has exactly the weight required in Section 6.1. Multiplication by $`e^{-i\theta}`$ shifts every frequency by one place, with bounded weight ratio. Now we can deal with the mean.

[↗ Background 12 · Norms](background.en.md#lesson-12)

<a name="folio-27"></a>

## 8　How can conservation settle the missing dimension?

Set $`\mathcal F=e^{-i\theta}V(L,\theta)/J_1'(b)`$. For the mean we have $`h_0=l_0=\gamma_0`$. The Wronskian makes $`R_1=aJ'_1(a)/(bJ'_1(b))`$ real. The linear change $`b(1-R_1^2)\gamma_0`$ only controls the real part. Project out the one remaining real condition by $`\Pi`$.

The linear inverse is bounded. Sections 1.1 and 1.2 of the paper give analytic dependence. The implicit function theorem now gives $`\gamma=\mathcal G(v)`$ solving $`\Pi\mathcal F=0`$ near $`v_0`$. To see why this handles nonlinear errors too, let $`D`$ be $`D_\gamma(\Pi\mathcal F)`$ at the base point. The iteration $`\gamma\mapsto\gamma-D^{-1}\Pi\mathcal F`$ has derivative zero there and becomes a contraction nearby.

Only $`V(L,\theta)=icJ_1'(b)e^{i\theta}`$ remains, with $`c`$ real. On $`0<x<L`$ multiply the equation by $`\bar V`$, integrate by parts and take imaginary parts. The volume terms are real and the inner trace is zero.

```math
0=\mathrm{Im}\int_0^{2\pi}\bar V V_x\,d\theta
 =-c\,J'_1(b)\,\mathrm{Re}\int_0^{2\pi} e^{-i\theta}V_x(L,\theta)\,d\theta .
```

![One example of cancellation and one hypothetical residual with the reference derivative. The proof only needs a nonzero coefficient in the total flux.](figures/balance.en.png)

*One example of cancellation and one hypothetical residual with the reference derivative. The proof only needs a nonzero coefficient in the total flux.*

At the base point $`V_x(L,\theta)=bJ'_1(b)e^{i\theta}`$. The coefficient of $`-c`$ equals $`2\pi bJ'_1(b)^2\approx3.97028`$ there and stays nonzero nearby. Thus $`c=0`$. The integral constraint became decisive once only one number remained.

[↗ Background 16 · Flux](background.en.md#lesson-16)

<a name="folio-28"></a>

## 8.1　One control is missing. Does the other still work?

Section 7 uses the same $`\gamma`$ for both walls. Change just its real constant term $`\gamma_0`$. The relative displacements are $`h_0=l_0=\gamma_0`$. In the absolute units of Section 3, the two moves are $`a\gamma_0`$ and $`b\gamma_0`$. The linearised change is

```math
\left(b-a\frac{J'_1(a)}{J'_1(b)}R_1\right)\gamma_0.
```

To find the direction of this complex coefficient, use the Wronskian $`J_1Y_1'-J'_1Y_1=2/(\pi r)`$. At $`a,b`$ the first term disappears. We obtain

```math
H_1(a)=iY_1(a)=\frac{-2i}{\pi a J'_1(a)},\qquad
 R_1=\frac{aJ'_1(a)}{bJ'_1(b)}\in\mathbb R .
```

Substitute and get $`b(1-R_1^2)\gamma_0`$. Could even this real multiplier vanish? Consider a radial energy. Set $`u=J_1`$. Differentiate by the product rule and insert $`r^2u''=-ru'-(r^2-1)u`$.

```math
\frac{d}{dr}\big[(ru')^2+(r^2-1)u^2\big]=2ru^2 .
```

Integrate from $`a`$ to $`b`$. This gives $`b^2J'_1(b)^2-a^2J'_1(a)^2=\int_a^b 2rJ_1(r)^2\,dr>0`$. Hence $`R_1^2<1`$. We really can use this dimension to change the real mean.

Why not free the imaginary part of $`\gamma_0`$ as well? Adding a tiny imaginary constant to $`1+\gamma`$ produces only tangential sliding to first order at the reference circles. Section 3.1 showed why this produces no signal on a zero wall. We fix this ineffective parameter. Another law will have to handle the imaginary mean.

[↗ Background 10 · Two controls](background.en.md#lesson-10)

<a name="folio-29"></a>

## 8.2　What does the implicit function theorem actually do?

First identify the unknowns. Given a local solution $`v`$ near the centre, we want to **choose both walls at once**. The parameter $`\gamma`$ encodes both. Fix $`\gamma`$, solve the outgoing problem on the inner wall and read the normalised complex error $`\mathcal F(\gamma,v)`$ on the outer line. Remove just its imaginary mean.

```math
\Pi F=F-i\,\mathrm{Im}\,F_0,\qquad
 \mathcal R(\gamma,v)=\Pi\mathcal F(\gamma,v).
```

Both input and output involve complex numbers, yet the spaces are real vector spaces for this argument. Taking $`\mathrm{Re}\,\gamma`$ and conjugating are only real linear.

Set $`D=D_\gamma\mathcal R(0,v_0)`$. Sections 3, 6 and 7 and the mean calculation give a bounded inverse. Continuous differentiability of the true residual also uses the forward estimates of Section 1.1 of the paper. Grant this step and try

```math
T_v(\gamma)=\gamma-D^{-1}\mathcal R(\gamma,v).
```

Its shape derivative at the base point is $`I-D^{-1}D=0`$. By continuity choose a small closed ball and a neighbourhood of backgrounds on which this derivative has norm at most $`1/2`$. Integrate along a line segment to get $`\|T_v(\gamma)-T_v(\eta)\|\le\|\gamma-\eta\|/2`$.

Bringing points closer does not suffice. If the ball has radius $`r_*`$, shrink the background neighbourhood to get $`\|T_v(0)\|\le r_*/2`$. This is possible because $`T_{v_0}(0)=0`$. Hence $`\|T_v(\gamma)\|\le\|\gamma\|/2+r_*/2\le r_*`$. No iterate escapes.

Iterate from any point in the ball. Successive differences decrease geometrically and the limit stays in the ball. At the limit $`T_v(\gamma)=\gamma`$. Multiply back by $`D`$ to get $`\mathcal R=0`$. We have killed **the projection of the true nonlinear residual**. The analytic implicit function theorem also gives real analytic dependence of $`\gamma=\mathcal G(v)`$ on the background. That will help us control feedback.

[↗ Background 15 · Implicit maps](background.en.md#lesson-15)

<a name="folio-30"></a>

## 8.3　From the source-free equation to the last real equality

Recall a formula from vector calculus. Expand each component by the product rule.

```math
\nabla\cdot(\bar V\nabla V)
 =|\nabla V|^2+\bar V\Delta V
 =|\nabla V|^2-|P'_\gamma|^2|V|^2 .
```

The right side is real. Thus the vector field $`\mathrm{Im}(\bar V\nabla V)`$ has zero divergence. Divergence measures net outflow. On integrating, fluxes along internal edges of small cells cancel in pairs and only the outer boundary remains. This is the meaning of Green’s identity here.

Use the rectangle $`[0,L]\times[0,2\pi]`$. At $`\theta=0,2\pi`$ the data agree and the outward normals are opposite, so those sides cancel. At $`x=0`$ the normal points along negative $`x`$, but $`V=0`$, so this side contributes nothing. At $`x=L`$ the normal points along positive $`x`$. We are left with

```math
0=\mathrm{Im}\int_0^{2\pi}\bar V(L,\theta)V_x(L,\theta)\,d\theta .
```

We obtained $`\mathcal F=ic`$. Undo the normalisation to get $`V=icJ_1'(b)e^{i\theta}`$. Remember the conjugate, $`\bar V=-icJ_1'(b)e^{-i\theta}`$. The minus sign in Section 8 comes from $`\mathrm{Im}(-iz)=-\mathrm{Re}\,z`$.

How can one integral suddenly imply vanishing everywhere? Imagine we still had $`\mathcal F=i\cos\theta`$. Against the reference derivative, the positive and negative halves would cancel. With a uniform $`ic`$ we can take $`c`$ outside. The remaining coefficient is strictly positive at the base point and stays away from zero by continuity.

Remember the scope of the first result. We can find two walls for **each sufficiently close local background**. The problem supplies only $`e^{iX_1}`$. Can a real scattering experiment bring the background received at the centre into that neighbourhood?

[↗ Background 16 · Flux](background.en.md#lesson-16)

<a name="folio-31"></a>

## 9　Now you have just one plane wave

We can choose both walls for any nearby background. We must now make such a background in a fixed large ball about the centre. We can divide the local field by a nonzero constant, which leaves its zeros alone. We must multiply back at the end to recover the unit incident wave.

Work backwards. Put $`e(\alpha)=(\cos\alpha,\sin\alpha)`$, $`X=r e(\theta)`$. The angular average we want is

```math
\int_0^{2\pi} e^{i\alpha}e^{-ie(\alpha)\cdot X}
 \frac{d\alpha}{2\pi}=-iJ_1(r)e^{i\theta}.
```

Check the sign by setting $`u=\alpha-\theta`$. The sine term is odd. What remains is $`i e^{i\theta}`$ times the derivative of $`J_0(r)=\int e^{-ir\cos u}\,du/(2\pi)`$. Use $`J_0'=-J_1`$.

![Magnitude of the equally spaced angular average on one scale. Dashed circles mark the first two theoretical roots. The counts refer to quadrature directions only.](figures/design.en.png)

*Magnitude of the equally spaced angular average on one scale. Dashed circles mark the first two theoretical roots. The counts refer to quadrature directions only.*

Put the centres at $`y_j=R e(\theta_j),\ \theta_j=2\pi j/N,\ R=N/5`$. The leading term of the wave from a distant disk to $`X`$ contains $`e^{-ie(\theta_j)\cdot X}`$, since $`|X-y_j|=R-e(\theta_j)\cdot X+O(1/R)`$. But the incident wave supplies a phase $`\phi_j=R\cos\theta_j`$ at that disk. We want $`\theta_j`$.

With arbitrary complex gains we would just multiply by $`e^{i(\theta_j-\phi_j)}`$. A tiny passive disk gives us a positive real weight to leading order. Take the real part of the desired gain and add 2 to keep the minimum positive.

```math
h_j=2+\cos(\theta_j-\phi_j),\quad
 h_j e^{i\phi_j}=2e^{i\phi_j}+\tfrac12e^{i\theta_j}
                  +\tfrac12e^{i(2\phi_j-\theta_j)} .
```

We obtain half the desired harmonic at the cost of two unwanted terms. Can we really discard both?

[↗ Background 17 · Modulation](background.en.md#lesson-17)

<a name="folio-32"></a>

## 9.1　Use a ring of imagined incoming waves as a design

In scattering theory a weighted superposition of plane waves over directions is called a **Herglotz wave**. In the convention of Section 9 it is

```math
H[g](X)=\int_0^{2\pi}g(\alpha)
 e^{-ie(\alpha)\cdot X}\,\frac{d\alpha}{2\pi}.
```

The vector $`e(\alpha)`$ points towards the source. Propagation is along $`-e(\alpha)`$. Each term is killed by $`\Delta+1`$. On any compact set we can differentiate under the integral in $`X`$, so the superposition solves the equation too, with no source at the origin.

First take $`g=1`$. Rotate the origin of angles to the direction of $`X`$, putting $`u=\alpha-\theta`$. Expand $`e^{-ir\cos u}`$. Odd powers average to zero. How do we average the even ones? Raise $`\cos u=(e^{iu}+e^{-iu})/2`$ to power $`2l`$. Only the term with $`l`$ positive and $`l`$ negative exponents contributes a constant. Thus

```math
\int_0^{2\pi}\cos^{2l}u\,\frac{du}{2\pi}
 =\frac{(2l)!}{2^{2l}(l!)^2}.
```

Cancel $`(2l)!`$ against the exponential series. What remains is exactly the series for $`J_0(r)`$ in Section 2.1. Now choose $`g=e^{i\alpha}`$. Differentiation as in Section 9 gives $`-iJ_1(r)e^{i\theta}`$.

We have acquired **a recipe for directions**. The wave reaching the centre from distant disk $`j`$ looks locally like $`e^{-ie(\theta_j)\cdot X}`$. We would like its coefficient to be a common constant times $`e^{i\theta_j}`$. That is a design target. Having an experimenter actually send all these incoming beams would break the single-incidence rule.

Conversely, the original $`e^{iX_1}`$ corresponds to a unit point mass at $`\alpha=\pi`$. Giving an ordinary function $`g`$ any finite value at just one point makes no difference to its integral. Section 14 of the proof guide uses this distinction to explain a control argument.

[↗ Background 21 · Point masses](background.en.md#lesson-21)

<a name="folio-33"></a>

## 9.2　Retaining a complex phase with a real weight

First try a communication model we can solve exactly. Take integers $`p,q`$. Print a cosine pattern on a ring and illuminate it with phase $`e^{iq\theta}`$. Multiplication gives

```math
\cos((p-q)\theta)e^{iq\theta}
 =\tfrac12 e^{ip\theta}+\tfrac12e^{i(2q-p)\theta}.
```

Take $`q=20,p=1`$. A real cosine of order 19 produces both orders 1 and 39 when illuminated. Multiply by $`e^{-i\theta}`$ and average. The first term leaves $`1/2`$. The second disappears. This is an example of **frequency mixing** in signal processing. Multiplication by a waveform shifts a spectrum. A real cosine contains two opposite rotations, so we get two shifts.

With real disks the incident phase is $`R\cos\theta`$. It does not fit a fixed $`q\theta`$. The algebra we can keep consists of three steps. Write the target as $`T=e^{i\theta}`$ and the received arrow as $`P=e^{i\phi}`$. Both have unit length.

```math
\begin{aligned}
 h&=2+\mathrm{Re}(T\bar P),\\
 hP&=2P+\tfrac12(T\bar P+\bar TP)P,\\
 &=2P+\tfrac12 T+\tfrac12\bar TP^2 .
 \end{aligned}
```

The last step uses only $`\bar P P=1`$. The incident phase cancels exactly once. In the final term it doubles and we also pick up a reversed target. The constant 2 lifts the weight into $`[1,3]`$ and leaves an extra term $`2P`$.

Why can we no longer just invoke Fourier orthogonality? The wave $`P=e^{iR\cos\theta}`$ itself contains many angular frequencies. The observation point supplies one more phase for each disk. We have to evaluate a continuous average and then compare it with finite sampling. These steps explain how the actual apparatus filters the unwanted terms.

[↗ Background 17 · Modulation](background.en.md#lesson-17)

<a name="folio-34"></a>

## 10　The fast terms get small only after averaging

The magnitude of the first term alone is always 2. First multiply by $`e^{-ie(\theta_j)\cdot X}`$, then take the discrete average. Replace it temporarily with an integral. The first term integrates to $`2J_0(|Re_x-X|)`$. For the last term Section 9 gives a magnitude at most $`|J_1(|2Re_x-X|)|/2`$. Both are $`O(R^{-1/2})`$ on a fixed ball.

What is the error in replacing the sum by the integral? On $`N`$ equally spaced angles a Fourier mode averages to zero unless its frequency is a multiple of $`N`$. The integral retains only frequency zero. Shift the Fourier integrals of these periodic entire functions to lines with imaginary part $`1`$ or $`-1`$. Coefficient $`m`$ is bounded by $`C_A e^{2R\sinh 1-|m|}`$. Summing the nonzero multiples bounds the aliasing error by

```math
C_A\,\frac{e^{-N+2R\sinh 1}}{1-e^{-N}} .
```

Now $`R=N/5`$ makes sense. Since $`2\sinh(1)/5<1`$, the error is exponentially small. Also $`2R\sin(\pi/N)\to2\pi/5`$, so neighbouring centres stay apart.

![The ticks at 56 sample sites give the weight as a function of phase error, plotted at right. A tick is a weight. Disk radii require a separate calculation.](figures/array.en.png)

*The ticks at 56 sample sites give the weight as a function of phase error, plotted at right. A tick is a weight. Disk radii require a separate calculation.*

It remains to choose the radius. For a tiny disk of radius $`\rho`$ the regular mean incident mode is $`p_0J_0(r)`$. Its cancelling outgoing coefficient is $`-p_0J_0(\rho)/H_0(\rho)\sim-i\pi p_0/(2\log(1/\rho))`$. Propagation contributes $`R^{-1/2}`$. For a contribution on the scale $`Mh_j/N`$ we therefore choose

```math
\rho_j=\exp\!\left(-\frac{\pi N}{2M\sqrt R\,h_j}\right).
```

This only designs a leading term. All the disk walls must still satisfy the boundary condition simultaneously.

[↗ Background 20 · Cancellation](background.en.md#lesson-20)

<a name="folio-35"></a>

## 10.1　Two ways the synthesis could fail

**First, the observation point need not be the origin.** Put $`Y=2Re_x-X`$, with polar angle $`\beta`$. Multiply the last term of Section 9.2 by the propagation phase and average.

```math
\tfrac12\int e^{-i\theta}e^{i e(\theta)\cdot Y}
 \frac{d\theta}{2\pi}=\tfrac i2 J_1(|Y|)e^{-i\beta}.
```

This is the conjugate of the target integral in Section 9. For $`|X|\le 4A`$ we have $`|Y|\ge2R-4A`$. We get decay throughout a ball of positive area. Use $`Y=R e_x-X`$ for the first term. The central region is larger than a point. Its scale $`A=b^2/a`$ was fixed before choosing the disk count.

**Second, a discrete sum can mistake one frequency for another.** At the $`N`$ disk positions, $`e^{i(N+1)\theta_j}`$ looks exactly like $`e^{i\theta_j}`$. This is called aliasing. Can we sum all the spurious frequencies and show that together they are small?

For $`f=\sum_m f_m e^{im\theta}`$, sum a geometric series to obtain

```math
\frac1N\sum_j f(2\pi j/N)-f_0=\sum_{l\ne0}f_{lN}.
```

Why does the right side converge quickly? For example take $`f(\theta)=e^{-i\theta}e^{ie(\theta)\cdot Y}`$. To compute $`f_m`$, move the contour to $`\theta-i`$ for $`m>0`$ and $`\theta+i`$ for $`m<0`$. The function is entire and periodic, so the vertical sides of the rectangle cancel. The factor $`e^{-im\theta}`$ that extracts the coefficient gains $`e^{-|m|}`$. The other two factors have magnitudes at most $`e`$ and $`e^{|Y|\sinh1}`$. Since $`|Y|\le 2R+4A`$, sum over $`m=\pm N,\pm2N,\ldots`$ and recover the geometric series in Section 10.

[↗ Background 20 · Cancellation](background.en.md#lesson-20)

<a name="folio-36"></a>

## 10.2　Why do two single-disk coefficients look different?

Near an isolated disk of radius $`\rho`$, let the regular mean mode be $`p_0J_0(r)`$. At $`r=\rho`$ we must cancel it by $`d_{\mathrm{out}}H_0(r)`$. Thus

```math
d_{\mathrm{out}}=-p_0\frac{J_0(\rho)}{H_0(\rho)} .
```

Write $`\ell=\log(1/\rho)`$. The [small-argument formula](https://dlmf.nist.gov/10.8.E2) gives $`J_0(\rho)=1+O(\rho^2)`$ and $`Y_0(\rho)=-(2/\pi)\ell+O(1)`$. Thus $`H_0(\rho)=-2i\ell/\pi+O(1)`$. Taking a reciprocal of a large number plus a bounded correction costs one extra $`1/\ell`$ in the error. We get

```math
d_{\mathrm{out}}=-\frac{i\pi p_0}{2\ell}+O(|p_0|\ell^{-2}).
```

For many disks it is helpful to treat each as an integral operator. Spread mathematical point sources around its rim and solve for the weighting of angles. Now let $`b_0`$ be the **constant term of the density**. Take the kernel $`H_0`$ and use angular mean as measure. For a source circle at $`\rho`$ and observation at $`r>\rho`$, this constant density gives

```math
b_0\int H_0(|X-\rho e(\alpha)|)\frac{d\alpha}{2\pi}
 =b_0J_0(\rho)H_0(r).
```

Indeed, for fixed $`X`$ the integrand is regular in the source variable inside the small disk. The circular average keeps only mode zero. Its value at the centre is $`H_0(r)`$, so multiply by $`J_0(\rho)`$. Hence $`d_{\mathrm{out}}=b_0J_0(\rho)`$. The two numbers agree at leading order but must be distinguished in exact identities.

Take $`r\downarrow\rho`$ from outside. Continuity of the single layer gives the self-interaction multiplier $`J_0(\rho)H_0(\rho)`$ for the constant mode. This is the origin of the next diagonal block.

[↗ Background 19 · Logarithms](background.en.md#lesson-19)

<a name="folio-37"></a>

## 11　Why do the disks not drown each other out?

Use $`H_0`$ as the kernel and angular mean as source measure. Split each unknown density into a constant and a mean-zero part. Write $`\mathsf P`$ for projection onto constants on individual disks and $`\mathsf D`$ for self-interaction. Between different disks use the kernel at the centres and collect the error in $`\mathsf E`$. The exact operator is

```math
\mathsf S=\mathsf D+\mathbf A_N\mathsf P+\mathsf E,\qquad
 (\mathbf A_N)_{jl}=H_0(|y_j-y_l|)\quad(j\ne l).
```

The matrix has zero diagonal. Separation bounds the kernel derivatives, so $`\|\mathsf E\|\le C N\max_j\rho_j`$. The centre term sees only constants, precisely where the inverse self-interaction is smallest. The logarithm gives $`\|\mathsf D^{-1}\mathsf P\|=O_M(N^{-1/2})`$. On the other modes the leading multiplier $`-i/(\pi|n|)`$ gives an isomorphism from mean-zero $`L^2`$ to mean-zero $`H^1`$, with inverse norm $`O(1)`$.

Adding absolute values gives $`O(\sqrt N)`$ for $`\|\mathbf A_N\|`$, hence only $`O_M(1)`$ after multiplication. Keep the phase. Equal spacing makes the matrix circulant. Each discrete Fourier vector gives an eigenvalue

```math
\sum_{\ell=1}^{N-1}H_0(2R\sin(\pi\ell/N))e^{-2\pi i m\ell/N}.
```

![For 64 to 65,536 disks, the absolute row sum and spectral norm are both divided by the square root of N. The power bound comes from a separate oscillatory-sum proof.](figures/ring.en.png)

*For 64 to 65,536 disks, the absolute row sum and spectral norm are both divided by the square root of N. The power bound comes from a separate oscillatory-sum proof.*

**Why a cube root?** On the first half-circle distance is comparable to $`\ell`$, so amplitude is of order $`\ell^{-1/2}`$. Sum magnitudes up to $`N^{2/3}`$ for a cost $`O(N^{1/3})`$. On a later block $`P\le\ell<2P`$, phase second differences are of order $`P/N^2`$, giving an unweighted bound $`O(N/\sqrt P)`$, then $`O(N/P)`$ after weighting. Where should the split be? Solve $`\sqrt P=N/P`$. See the [proof guide](proof.en.md) for the summation.

Thus $`\|\mathbf A_N\|=O(N^{1/3})`$ and $`\|\mathsf D^{-1}(\mathbf A_N\mathsf P+\mathsf E)\|\to0`$. A geometric series now solves for the full density, including repeated scatterings. Write $`W_N`$ for the resulting correction and $`K_N`$ for its restriction to the central ball.

[↗ Background 20 · Cancellation](background.en.md#lesson-20)

<a name="folio-38"></a>

## 11.1　Beyond the mean there are infinitely many modes

The coefficient $`b_0`$ cancels only the mean boundary value. The true wall must be quiet **at every point**, so we also need a mean-zero density $`\sigma(t)`$. Look at a disk acting on itself. Two points on its rim are separated by the chord $`2\rho|\sin((t-s)/2)|`$. Insert this into the small-argument formula of Section 10.2.

The constant part handles $`b_0`$. On mean-zero densities even the $`\log\rho`$ term drops out. The main remaining kernel is

```math
\frac{2i}{\pi}\log\left(2|\sin((t-s)/2)|\right).
```

Why is this singular function so convenient? First take $`0<u<1`$, expand $`\log(1-ue^{ix})`$ and take real parts.

```math
\log|1-ue^{ix}|=-\sum_{l\ge1}\frac{u^l\cos(lx)}{l}.
```

Let $`u\uparrow1`$. The series converges in mean square since $`\sum 1/l^2<\infty`$. On the left we have pointwise convergence to the desired logarithm except at $`x=0\bmod 2\pi`$. Thus the complex coefficient for $`n\ne0`$ is $`-1/(2|n|)`$. Restore the factor $`2i/\pi`$ to get $`-i/(\pi|n|)`$.

Now check the spaces on both sides. Density mode $`\sigma_n`$ gives output mode $`-i\sigma_n/(\pi|n|)`$. Differentiate in angle and the factor $`in`$ cancels the denominator in magnitude. Thus the leading operator maps mean-zero $`L^2`$ invertibly to mean-zero $`H^1`$.

The remainder contains an extra chord length squared times a logarithm. After one angular derivative it is still integrable, giving operator error $`O(\rho^2(1+|\log\rho|))`$. A geometric series absorbs this small perturbation of an invertible operator. It is the inverse on constants that gets small with the disk. The remaining modes stay in the exact solution.

[↗ Background 08 · Layers](background.en.md#lesson-08)

<a name="folio-39"></a>

## 11.2　Finding the worst interference with four disks

Put a disk at each corner of a square. Call the transfer factor between neighbours $`a_1`$ and across a diagonal $`a_2`$. Start with propagation between centres. Going clockwise gives

```math
A_4=\begin{pmatrix}
 0&a_1&a_2&a_1\\
 a_1&0&a_1&a_2\\
 a_2&a_1&0&a_1\\
 a_1&a_2&a_1&0
 \end{pmatrix}.
```

Start with $`(1,1,1,1)`$. Each row receives $`2a_1+a_2`$. Try $`(1,-1,1,-1)`$. The first row receives $`-2a_1+a_2`$, the second its negative. The output keeps the alternating pattern with multiplier $`-2a_1+a_2`$.

Now use $`(1,i,-1,-i)`$. In the first row the neighbours cancel and leave $`-a_2`$. Each of the other three components also equals the input multiplied by $`-a_2`$. The last pattern $`(1,-i,-1,i)`$ has the same multiplier. These four inputs are mutually orthogonal. For **any input**, expand along these four directions. The worst gain in Euclidean norm is exactly the maximum magnitude among $`2a_1+a_2,-2a_1+a_2,-a_2`$.

A matrix whose rows shift this way is called circulant. For $`N`$ points substitute $`u_j=e^{2\pi i mj/N}`$ and let $`l=j-\nu`$.

```math
(A_Nu)_j=\sum_\nu A_{j\nu}u_\nu
 =u_j\sum_l A_{l0} e^{-2\pi i ml/N}.
```

This is precisely the sum in Section 11. The number and positions of the centres determine this matrix. Disk sizes enter later in their individual self-interaction inverses. The radii may differ because only propagation between centres used the circulant structure. Assuming rotational symmetry of the entire apparatus would throw away our most important design freedom.

[↗ Background 05 · Fourier modes](background.en.md#lesson-05)

<a name="folio-40"></a>

## 12　Is it still the same incoming wave?

Let $`\gamma_H=\sqrt{2/\pi}\,e^{-i\pi/4}`$ be the coefficient of the distant outgoing kernel. The disk response supplies one $`-i`$ and the angular integral another. The focusing factor is $`\lambda=-M\gamma_H e^{iR}/2`$. Measure the error in $`L^2`$ on $`B_{4A}`$, $`A=b^2/a`$. Equation (11) of the paper gives

```math
v_f=\frac{p+K_N p}{\lambda},\qquad
 \|v_f-v_0\|\le C_A/M+C_{M,A}N^{-1/6}.
```

Put the centre back. The array also receives the outgoing central field. For a trial shape $`\gamma`$ write $`s_\gamma[v]`$ for central scattering. Both background and shape must satisfy

```math
T_\gamma v=K_N s_\gamma[v],\qquad
 v=(I-T_\gamma)^{-1}v_f,\qquad \gamma=\mathcal G(v).
```

![Follow the plane wave from the left and the feedback from the right. The array receives the central outgoing wave as well as the plane wave. Arrows show dependencies, with only part of the array drawn.](figures/roundtrip.en.png)

*Follow the plane wave from the left and the feedback from the right. The array receives the central outgoing wave as well as the plane wave. Arrows show dependencies, with only part of the array drawn.*

The central scattered wave and its shape derivative on the distant disks are $`O(R^{-1/2})`$. The array-to-centre map stays bounded for fixed $`M`$. Thus $`T_\gamma`$ and its shape derivative are small. Fix a sufficiently large $`M`$, then a sufficiently large finite $`N`$. The map $`\gamma\mapsto\mathcal G((I-T_\gamma)^{-1}v_f)`$ takes the chosen small closed ball into itself with derivative norm below $`1/2`$. Denote the resulting shape and background by $`\gamma_*,v_*`$.

Isolate the incoming wave. Put $`s_c=\lambda s_{\gamma_*}[v_*]`$, $`W=W_N[p+s_c]`$. In the central ball $`p+W=\lambda v_*`$. The total field

```math
U=p+s_c+W
```

vanishes on both central walls and, by the exact boundary equation, on every small disk. Only $`p=e^{iX_1}`$ comes in. Both other terms radiate out. We can apply the restriction argument from Section 1.

[↗ Background 24 · Quantifiers](background.en.md#lesson-24)

<a name="folio-41"></a>

## 12.1　Which unknown are we contracting this time?

Unpack Section 12 one layer at a time. Suppose we have drawn the inner wall and fixed $`\gamma`$ for now. We still need the densities around the disks and the actual background $`v`$ received at the centre.

**Start at the rims.** Given regular illumination $`f`$ near the disks, the boundary equation is $`\mathsf S\mu=-f`$. Multiply by $`\mathsf D^{-1}`$ on the left to get $`(I+L_N)\mu=-\mathsf D^{-1}f`$. Section 11 gave $`\|L_N\|<1`$. Hence

```math
\mu=-(I-L_N+L_N^2-L_N^3+\cdots)\mathsf D^{-1}f .
```

This includes every repeated scattering between disks in $`W_N[f]`$. The map $`K_N`$ simply reads that result in the central ball. It has yet to include the response of the central object.

**Now find what the centre hears.** The disks actually receive $`f=p+\lambda s_\gamma[v]`$. The centre must receive $`\lambda v=p+K_N f`$. Substitute the first equation into the second and divide by $`\lambda`$.

```math
v=\frac{p+K_N p}{\lambda}+K_Ns_\gamma[v]
 =v_f+T_\gamma v .
```

The inverse this time is $`I+T_\gamma+T_\gamma^2+\cdots`$. Why all plus signs? Moving the feedback term to the left gives $`(I-T_\gamma)v=v_f`$. Each power makes one more trip from centre to ring to centre.

**Only now release $`\gamma`$.** Input a shape $`\gamma`$ and calculate $`v`$. The shape that can produce two quiet walls for this $`v`$ is $`\mathcal G(v)`$. Only if the returned shape equals $`\gamma`$ can a single shape meet both calculations and the promise of Section 8.

We must justify this last step quantitatively. A small echo alone does not ensure that returned shapes get closer to each other.

[↗ Background 23 · Feedback](background.en.md#lesson-23)

<a name="folio-42"></a>

## 12.2　How far apart are small output and small gain?

Take $`f_\delta(x)=\delta\sin(x/\delta^2)`$. For any input its output has magnitude at most $`\delta`$. But at zero the derivative is $`1/\delta`$. A small output can be extremely sensitive to small changes of input.

Try two inner walls $`\gamma,\eta`$. Section 12.1 gives $`v_\gamma=v_f+T_\gamma v_\gamma`$ and $`v_\eta=v_f+T_\eta v_\eta`$. Subtract, then add and subtract $`T_\gamma v_\eta`$.

```math
(I-T_\gamma)(v_\gamma-v_\eta)
 =(T_\gamma-T_\eta)v_\eta .
```

When $`\|T_\gamma\|\le1/2`$, the geometric series gives $`\|(I-T_\gamma)^{-1}\|\le 2`$. Hence

```math
\|v_\gamma-v_\eta\|
 \le 4\|v_f\|\,\|T_\gamma-T_\eta\|.
```

The other 2 comes from the same estimate on $`v_\eta`$. We can now see why equation (2) of the paper includes a first derivative with respect to shape. It gives $`\|T_\gamma-T_\eta\|\le C_M R^{-1/2}\|\gamma-\eta\|`$. Apply a local derivative bound $`C_G`$ for $`\mathcal G`$. The difference between the returned shapes is at most

```math
4 C_G\|v_f\| C_M R^{-1/2}\|\gamma-\eta\| .
```

Fix $`M`$ first, then increase $`N`$ to bring the coefficient below $`1/2`$. Meanwhile, at shape $`0`$, the background $`v_f`$ is near $`v_0`$, feedback is small and $`\mathcal G(v_0)=0`$. Make the returned shape lie within half the chosen radius. Now the entire ball is invariant as in Section 8.2.

No disk position or radius still has to go to a limit. The contraction finds a shape that returns to itself in a single fixed configuration of finitely many disks.

[↗ Background 23 · Feedback](background.en.md#lesson-23)

<a name="folio-43"></a>

## 13　Remove one ingredient and see where the argument stops

**Could we use $`J_0`$?** There are still nodal circles. But the pair of orders in Section 3 would become $`\pm n`$. The transfer difference would be $`R_n-\bar R_n`$. The leading terms at large order are the same real number. With the same exponential weight the difference tends to zero. The argument for uniformly bounded inverses fails. This diagnoses a feature of this particular method. It cannot rule out every other construction.

**Could we settle for arbitrarily small error?** On the real line $`x+i\varepsilon`$ approaches $`x`$ uniformly, yet has no real zero for any $`\varepsilon>0`$. We need a zero in one fixed physical experiment. Fixing the number of disks before solving a fixed-point equation in a complete space keeps those two quantifiers separate.

**Why is the inner wall real analytic?** The conformal coordinates are holomorphic inside the strip, so the outer line at $`x=L`$ is automatically analytic. The inner wall is an endpoint. Initially we have only finite regularity there. Freeze the final background, which is regular in a larger ball. Its rotations $`v_\alpha(X)=e^{i\alpha}v(e^{-i\alpha}X)`$ depend real analytically on $`\alpha`$. Local uniqueness of wall selection gives $`\mathcal G(v_\alpha)(\xi)=\mathcal G(v)(\xi-i\alpha)`$. The factorial derivative bounds on the left become exponential Fourier decay on the right. This rotation analyses one fixed solution. We take no further measurements.

**How do we recover the given wavenumber and direction?** Choose $`Q(1,0)=d`$ by rotation. Put $`X=kQ^T x`$. Then $`\Delta_x=k^2\Delta_X`$ and $`e^{iX_1}=e^{ikd\cdot x}`$. Rotate both configurations and scale by $`1/k`$. Equality on the common exterior survives.

**One last check.** Would a nonzero Dirichlet eigenfunction in the shell by itself imply equality of the exterior fields? No. We would also have to match the derivatives taken in the same normal direction on both sides of the outer wall. Otherwise integration by parts leaves a source on the interface. Restricting a single physical solution handles that condition automatically.

The construction produces a pair for each prescribed incident wave. The common disks are part of the obstacle. Removing them, requiring one connected object or asking a fixed pair to work for every direction would change the question. The [proof guide](proof.en.md) and the [paper](paper.en.md) explain where each estimate enters.

[↗ Background 04 · Matching](background.en.md#lesson-04)
