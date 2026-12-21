# From ruling it out to making it work

[中文](proof.zh.md) · [PDF](proof.en.pdf) · [TeX](tex/proof.en.tex) · [Index / 目录](README.md) · [Lab · download and open](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/lab.html) · [Worked examples](../tools/worked_examples.py) · [Background lessons](background.en.md) · [Collected edition with return links](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/volume.en.pdf)

<a name="folio-01"></a>

Turn the inverse problem around. Suppose I already owned a device that fooled every distant receiver. What might I see if I walked right up to it?

The simplest possibility is an object surrounded by a layer of air. Somewhere in that air the acoustic pressure vanishes along a whole closed curve at all times. Fill the object out to the curve. The wave in the space that remains can carry on exactly as before.

![Only the central filling changes. The fields agree at X and everywhere else in the common exterior. The gold disks are schematic in number, radius and spacing.](figures/samefield.en.png)

*Only the central filling changes. The fields agree at X and everywhere else in the common exterior. The gold disks are schematic in number, radius and spacing.*

A proof of uniqueness would have to rule this out for every allowed configuration. It would also have to deal with boundaries that cross, among other possibilities. A counterexample needs just one arrangement of the kind above. Three choices turn the picture into a design problem.

**What will make the second zero?** We are given one unit plane wave $`p`$. We get to design the obstacles $`B`$ common to both experiments. Even with a single measurement they can scatter the incident wave back towards the centre.

**Which curve must be quiet?** Put in the actual inner object $`H`$ and start with the outer circle as a movable measurement line. The direct problem enforces the inner zero. We must arrange the two readings on the outer line to vanish together.

**How close is close enough?** Prescribing two exact circles would impose infinitely many conditions at once. If every background near one reference wave admits a suitable pair of walls, it will suffice for the array to reach an open neighbourhood.

This guide follows the mathematical reasons for those choices. The [undergraduate example](college.en.md) works through the numbers. The equation numbers here refer to the [research paper PI525](paper.en.md). We will pause where a tempting shortcut would break the argument.

[↗ Background 01 · Boundaries](background.en.md#lesson-01)

<a name="folio-02"></a>

## 0.1　Why would one first try to rule this out?

One input with outputs in every direction suggests two competing intuitions. We have very little input, yet we read infinitely many numbers. A calculation shows both the strength and the limits of the latter argument.

Let $`p_d(X)=e^{ikd\cdot X}`$. Translate the object by $`h`$. Try $`e^{ikd\cdot h}U(X-h)`$ for the new solution. It still vanishes on the translated wall. Its plane wave satisfies $`e^{ikd\cdot h}p_d(X-h)=p_d(X)`$. Now follow the scattered part along $`X=r\omega`$ at large distance.

```math
|r\omega-h|=r-\omega\cdot h+O(1/r).
```

Insert this in the leading wave $`r^{-1/2}e^{ikr}`$. The complex coefficient satisfies

```math
F_{D+h}(\omega;d)=e^{ik(d-\omega)\cdot h}F_D(\omega;d).
```

If we retain only intensity, every translation escapes detection. With complex readings, wherever $`F_D`$ is nonzero on a small observation arc, equality forces $`k(d-\omega)\cdot h`$ to be an integer multiple of $`2\pi`$ along the arc. Continuity fixes that integer. Differentiate in angle to get $`\omega^\perp\cdot h=0`$. An arc of directions already forces $`h=0`$.

One illumination with full complex readings really can eliminate a large set of apparently indistinguishable objects. Checks such as PI432 show that replacing complex values by intensities too early could lose the very information that made this inference possible.

Now try applying that calculation to a thickening of the central object. If the scattered functions in the common exterior agree point by point, where could we find a phase difference of this kind? This takes us back to the near field to look for a whole boundary on which the total wave vanishes.

[↗ Background 06 · Eigenvalues](background.en.md#lesson-06)

<a name="folio-03"></a>

## 0.2　If only finitely many shapes survive, what can still go wrong?

Fix a complete complex record $`F`$. How many objects can produce it? [PI519 and PI521](notes.en.md) develop a useful count. Start with the easiest picture, strict nesting, to see where the budget comes from.

Suppose two central objects with the same data satisfy $`\overline H\subset O`$. Equality at large distance propagates to the larger wall by unique continuation. Thus the smaller configuration has total field on the shell $`S=O\setminus\overline H`$ satisfying

```math
-\Delta U=k^2 U,\qquad U|_{\partial S}=0 .
```

A stretched drumhead has certain frequencies at which free vibration is possible. A value $`k^2`$ allowing a nonzero solution of this equation is a Dirichlet eigenvalue. A solution is an eigenfunction. Constant multiples count as the same shape. We count independent patterns.

Here two independent real patterns are needed. If $`\alpha\mathrm{Re}\,U+\beta\mathrm{Im}\,U=0`$ in the shell, real analytic continuation takes this relation to the whole connected exterior of the smaller object. Walk far along the incident direction. Take two sequences of points at phases $`2\pi j`$ and $`2\pi j+\pi/2`$. Scattering tends to zero on both. The first forces $`\alpha=0`$ and the second $`\beta=0`$.

The first eigenvalue on a connected domain is simple. Thus the shell consumes at least three spectral positions at or below $`k^2`$. Extend functions on disjoint shells by zero into a common larger region. Disjoint supports keep the Rayleigh quotient of any combination below or equal to the largest individual quotient. There are only finitely many such spectral positions in a fixed enclosing domain.

For crossing candidates the notes split the family using shared components and outer hulls. Even this budget for nesting reveals the limit. A bound on chain length can still allow one genuine difference. Perhaps a single shell can afford the cost. What else must it satisfy?

[↗ Background 01 · Boundaries](background.en.md#lesson-01)

<a name="folio-04"></a>

## 0.3　Why did the count reach three?

Begin with a string of length $`\pi`$ held at both ends. The first values allowing a nonzero solution to $`-u''=\lambda u`$ are $`1,4,9`$, with shapes $`\sin x,\sin2x,\sin3x`$. Multiplying $`\sin x`$ by 7 changes the amplitude while keeping the shape. We count linearly independent shapes.

How can the shape tell us about frequency? Compare the cost of spatial variation with the size of the displacement. On $`S`$ define the Rayleigh quotient

```math
Q(f)=\frac{\int_S|\nabla f|^2}{\int_S|f|^2}.
```

Integration by parts gives $`Q(f)=\lambda`$ for a Dirichlet eigenfunction. With orthonormal eigenfunctions $`\varphi_j`$, the same calculation gives

```math
Q\!\left(\sum_j c_j\varphi_j\right)
 =\frac{\sum_j\lambda_j|c_j|^2}{\sum_j|c_j|^2}.
```

Mix the first two string modes in equal proportions to get $`2.5`$. This need not be an eigenvalue. What matters is whether we can find a subspace in which **every** nonzero combination has quotient at most a specified threshold.

Suppose only the first $`l`$ eigenvalues, counted with multiplicity, lie at or below the threshold. Such a subspace has dimension at most $`l`$. Otherwise $`l`$ linear constraints in dimension $`l+1`$ would leave a nonzero combination orthogonal to all the first $`l`$ modes. Its remaining modes would have larger eigenvalues, contradicting the quotient bound. This is the use of the min–max principle here.

Back to the shell. On a connected domain the lowest fixed-boundary mode has one independent shape, by simplicity of the first Dirichlet eigenvalue. Our two real readings are independent and both belong to $`k^2`$. Their two places in the list must therefore be preceded by at least one lower mode. Three places are needed. Only two of them are required to have the prescribed frequency.

[↗ Background 06 · Eigenvalues](background.en.md#lesson-06)

<a name="folio-05"></a>

## 1　What can we learn from an inadmissible example?

Let the two walls enclose the shell $`S=O\setminus\overline H`$. If the two total fields agree outside, the smaller configuration's field restricts to a Helmholtz solution with zero boundary values on the shell. Why not simply choose a resonant shell?

Half of the interface data are missing. Take an eigenfunction $`u`$ in the shell and the physical total field $`U_+`$ outside the larger obstacle. They both vanish on the outer wall. Join them and integrate by parts against a test function $`\varphi`$. The outward normals on the two pieces point in opposite directions. The surviving interface term, up to overall sign, is

```math
\int_{\partial O}\varphi\,(\partial_\nu u-\partial_\nu U_+)\,ds ,
```

where both derivatives point out of $`O`$. A nonzero mismatch would put a source in the air. Write $`Q_d`$ for the exterior derivative and $`Y`$ for the space of derivatives in that same direction of zero-trace shell modes. The event we once sought to exclude was $`Q_d\in Y`$. An eigenvalue alone tells us only that the shell can support a wave.

One example matches both data. Set $`k=1`$, use the first two positive zeros $`a,b`$ of $`J_1`$ for the radii and put $`v_0=J_1(r)e^{i\theta}`$ everywhere. The derivatives match automatically. We have used the same function throughout.

![Two readings of the same reference wave a quarter cycle apart, on one scale. The dashed diameters move. Both solid circles stay at zero.](figures/quadrature.en.png)

*Two readings of the same reference wave a quarter cycle apart, on one scale. The dashed diameters move. Both solid circles stay at zero.*

This example violates the incident condition. At infinity $`v_0=O(r^{-1/2})`$, whereas we require $`e^{iX_1}+O(r^{-1/2})`$. An outgoing correction cannot bridge that gap. Any attempt to exclude the example using only shell equations and boundary identities deserves scrutiny.

It teaches us two things. Restricting a single solution handles matching automatically. And we can use $`v_0`$ for comparison near the centre without inheriting its behaviour at infinity. The physical solution will have a far field of its own.

[↗ Background 06 · Eigenvalues](background.en.md#lesson-06)

<a name="folio-06"></a>

## 1.1　Why is one missing normal derivative so troublesome?

Reduce the question to a line. Take $`u(x)=\sin x`$ for $`x<0`$ and $`u(x)=2\sin x`$ for $`x>0`$. Both sides solve $`u''+u=0`$. Assign value zero at the join. The graph is continuous. Its slope jumps from 1 to 2.

Here is a direct test of the join. If the whole function were source-free, integrating the equation from $`-\epsilon`$ to $`\epsilon`$ would give

```math
u'(\epsilon)-u'(-\epsilon)+\int_{-\epsilon}^{\epsilon}u(x)\,dx=0 .
```

As $`\epsilon\downarrow0`$ the left side tends to 1. That extra 1 requires a point source at the join. In the plane the additional source would be distributed along a curve.

Choose a basis $`\phi_1,\ldots,\phi_m`$ for the shell eigenspace with zero boundary values. Use the same outward unit normal $`\nu`$ on the outer wall. Call the normal derivatives of these basis functions $`q_j`$. The incident wave and exterior objects determine the larger configuration’s normal derivative $`Q_d`$. For fixed geometry, matching requires $`m`$ complex numbers satisfying

```math
Q_d(X)=\sum_{j=1}^m c_j q_j(X)
 \quad\text{for all }X\in\partial O.
```

We have finitely many coefficients with which to fit an entire function on the wall. Calling the span of those boundary functions $`Y`$, we recover $`Q_d\in Y`$. Equal normal derivatives and zero values cancel both boundary terms in integration by parts. The exterior already has the correct radiation behaviour. Now the pieces really join.

**If the condition is so demanding, why could it still hold?** The finite-dimensional comparison fixed $`H,O,B`$. The problem allows us to choose them. Every inner wall change may change $`Y`$, while exterior disks also change $`Q_d`$. To disprove the universal assertion we can arrange to read the two sets of data on opposite sides of one solution.

[↗ Background 04 · Matching](background.en.md#lesson-04)

<a name="folio-07"></a>

## 1.2　What illuminated the object in the inadmissible example?

Write $`X=(r\cos\theta,r\sin\theta)`$, $`e(\alpha)=(\cos\alpha,\sin\alpha)`$ and $`dm=d\alpha/(2\pi)`$. If we could choose the strength and phase of illumination in every direction, we could form

```math
\int i e^{i\alpha}e^{-ie(\alpha)\cdot X}\,dm(\alpha)
 =J_1(r)e^{i\theta}.
```

Each term on the left is a plane wave at the same wavenumber. Its coefficient turns once with direction. Such an angular integral is called a Herglotz wave. [Section 9.1 of the undergraduate reader](college.en.md) derives the identity by a power series. It also explains something an intensity plot can hide. At $`X=0`$ the arrows cancel. Away from the centre, differences in path length disturb that cancellation until another zero circle is reached.

Only one direction is allowed. No numerical method can identify the two incident fields as functions on the whole plane. The angular density on the left is smooth. The prescribed incidence has a single atom in direction. One field decays at infinity and the other does not.

Change the question. Inside radius $`4b^2/a`$ alone, could the actual background after division by a nonzero complex constant approximate this reference wave sufficiently well? Put many disks outside the region. Each receives the original illumination and sends some wave back from its own direction. For the central object it looks like an extra incident contribution. In the full experiment it is an outgoing scattered wave induced by the original plane wave.

One function can play two roles in two regions. Each scattered wave must be outgoing at infinity. In the central ball the field from the distant disks just has to solve the local equation smoothly. This separates a local design problem from the global physical condition. Before investing in the disks, Section 2 asks how much error the local problem can take.

[↗ Background 21 · Point masses](background.en.md#lesson-21)

<a name="folio-08"></a>

## 1.3　Even all spatial frequencies can miss the key information

Here is a route worth trying and worth understanding when it stalls. The acoustic wavenumber is fixed at $`k`$. What if we Fourier transform the field in a whole bounded shell and inspect **other spatial frequencies** for added constraints?

Let $`v`$ be any zero-boundary eigenfunction on a smooth shell $`S`$ with $`(\Delta+k^2)v=0`$. Extend it by zero to $`V`$. Test it with $`E(X)=e^{-i\xi\cdot X}`$, so $`\widehat V(\xi)=\int_S v E\,dX`$. Integrate by parts twice on the shell. Since $`v`$ vanishes on the walls and $`\Delta E=-|\xi|^2 E`$, we get

```math
(k^2-|\xi|^2)\widehat V(\xi)
 =\int_S (v\Delta E-E\Delta v)\,dX
 =-\int_{\partial S}E\,\partial_\nu v\,ds .
```

Define the boundary distribution $`\mu=-\partial_\nu v\,ds`$. The right side is $`\widehat\mu(\xi)`$. The normal points out of the shell, hence into the hole at the inner wall. At every $`|\xi|=k`$ the right side must vanish. Away from that circle we even know how the quadratic factor enters.

We may give both components of $`\xi`$ complex values. Replace the real expression for its squared length by $`\xi_1^2+\xi_2^2`$. If the shell lies in $`B_R`$, the modulus of the exponential immediately gives

```math
|\widehat V(\xi)|\le\|V\|_{L^1} e^{R|\mathrm{Im}\,\xi|}.
```

Compact support allows any number of derivatives under the integral, giving an entire function. This illustrates the elementary direction of Paley–Wiener theory. But read the calculation again. Which line used the prescribed plane wave at infinity? None did. Even the inadmissible example of Section 1.2 passes these checks. The identities by themselves still cannot decide whether the actual exterior data $`Q_d`$ match a normal derivative from the shell measured in the same direction.

[↗ Background 05 · Fourier modes](background.en.md#lesson-05)

<a name="folio-09"></a>

## 2　Which stability statement do we need?

“Nearby fields keep their zero curves” fails an elementary test. Replace $`x`$ by $`x+i\varepsilon`$. All real zeros vanish. Even within the Helmholtz equation, replace $`\sin x`$ by $`\sin x+i\varepsilon\cos x`$. Both functions solve $`u''+u=0`$, yet the two parts of the perturbed function have no common real zero for $`\varepsilon\ne0`$.

![The axes record two readings at a point. The open circle is the target. A horizontal adjustment can miss it for every setting.](figures/miss.en.png)

*The axes record two readings at a point. The open circle is the target. A horizontal adjustment can miss it for every setting.*

The local result in PI525 lets us **change the object that determines the solution**. Put $`A=b^2/a`$. Take regular Helmholtz solutions on $`B_{4A}`$, measured in $`L^2`$, as the space $`\mathcal V`$. For a background $`v`$ and a trial object $`H_g`$, solve for the outgoing field $`s_g[v]`$ with value $`-v`$ on the inner wall. This exterior problem makes sense even if $`v`$ is defined only in the central ball. Let $`O_g`$ be the region inside the measurement line.

We want some $`\delta>0`$ and a rule $`\mathcal G`$ such that

```math
\|v-v_0\|_{\mathcal V}<\delta
 \quad\Longrightarrow\quad
 g=\mathcal G(v),\qquad (v+s_g[v])|_{\partial O_g}=0 .
```

The inner condition $`(v+s_g[v])|_{\partial H_g}=0`$ holds from the outset. The local result also bounds the first derivative of $`\mathcal G`$. At the end we will need that estimate as much as existence itself.

Why insist on an open neighbourhood? We plan to illuminate real disks with the original plane wave. However tiny we make them, we cannot dictate the complex coefficient of every returning wave. An open neighbourhood lets us meet the design requirement by an error estimate. The zero boundary conditions remain exact.

[↗ Background 15 · Implicit maps](background.en.md#lesson-15)

<a name="folio-10"></a>

## 2.1　Can we differentiate a field on a moving domain?

Consider a function defined only for $`x>0`$. Move the endpoint to $`\varepsilon`$. If the next solution exists only for $`x>\varepsilon`$, subtracting the two solutions at the old endpoint may be meaningless.

So **fix labels and move physical points**. Choose coordinates $`X_g`$ mapping a fixed annulus to the deformed one. Near the two walls use $`P_g`$ of Section 5. Farther away keep the coordinates unchanged. Call the field $`U_g`$. Pull each solution back to the fixed region and compare $`U_g(X_g(y))`$ at one label $`y`$.

Differentiate along a perturbation $`g(\varepsilon)`$. Call the initial physical position $`x`$ and its velocity $`Z(x)`$. The chain rule splits this derivative.

```math
\frac{d}{d\varepsilon}U_{g(\varepsilon)}(X_{g(\varepsilon)}(y))
 \bigg|_0=\dot U(x)+\nabla U_0(x)\cdot Z(x).
```

The left side follows a label. It is the material derivative. Subtract the effect of the moving observation point to obtain the field variation $`\dot U`$ that propagates in Section 3. Form the difference first on compact regions away from the wall where every small perturbation is defined. Read its boundary value from the fixed-label zero trace.

At the inner wall the left side vanishes, giving $`\dot U=-\nabla U_0\cdot Z`$. At the base $`U_0=v_0`$ is constant along the wall, so only the outward component $`ah`$ counts. This gives boundary value $`-aJ'_1(a)e^{i\theta}h`$. When reading the variation on the moving outer line we must **add back** $`bJ'_1(b)e^{i\theta}l`$.

This explains the formula. To justify the differentiation we still need differentiability of the pulled-back field with respect to $`g`$, together with a trace on the outer line. Section 6 starts from the weak equation.

[↗ Background 09 · Moving points](background.en.md#lesson-09)

<a name="folio-11"></a>

## 3　Read the choice of reference wave from its first variation

Imagine a curve close to the outer circle. Moving it samples the field at neighbouring points. Moving the inner wall requires a new scattered field. At the reference circles the two effects fit on one line.

Let $`h,l`$ be the **relative** radial displacements at the inner and outer walls. Rotate and normalize the outer trace as $`\mathcal F=e^{-i\theta}U|_{\partial O_g}/J'_1(b)`$, using the parametrizing angle. Put $`R_j=H_j^{(1)}(b)/H_j^{(1)}(a)`$. Equation (5) reads

```math
\delta\mathcal F_n=b\,l_n-C R_{|1+n|}h_n,\qquad
 C=\frac{aJ'_1(a)}{J'_1(b)} .
```

Moving the measurement line contributes the real function $`b\,l`$. The inner wall must first cancel the new value $`aJ'_1(a)e^{i\theta}h`$. It then sends that correction outwards. Why does the transfer factor use order $`1+n`$? The factor $`e^{i\theta}`$ has shifted the frequency up by one.

![The ripple is exaggerated. At right each harmonic has unit amplitude over one turn, with its real and imaginary parts shown separately. The last column gives the transfer magnitudes.](figures/split.en.png)

*The ripple is exaggerated. At right each harmonic has unit amplitude over one turn, with its real and imaginary parts shown separately. The last column gives the transfer magnitudes.*

Take mode $`n>0`$ and subtract the conjugate of mode $`-n`$. The $`l_n`$ term disappears. What controls the imaginary error is proportional to

```math
R_{n+1}-\overline{R_{n-1}} .
```

Had we used the radial $`J_0`$ and two of its zero circles, the corresponding difference would have been $`R_n-\bar R_n`$. The common real leading term at large order cancels. The same weighted inverse would degenerate at high frequencies. With a wave that turns once, the leading terms split. That is why we will go to some trouble to make the phases supplied by the disks turn once around the array.

Two tasks remain. A nonzero denominator lets us solve at any particular order. Control of its rate of decay lets us put the whole series back together.

[↗ Background 09 · Moving points](background.en.md#lesson-09)

<a name="folio-12"></a>

## 3.1　Where would a purely radial standing wave get stuck?

Keep two zero circles. To see why we want an angular factor, try a reference mode $`J_j(r)e^{ij\theta}`$, temporarily taking $`a,b`$ to be two of its positive zeros. We are testing the linearisation, without asserting an existence theorem at every $`j`$.

Perturb the inner wall with $`h(\theta)=\cos(n\theta)`$. For $`n>j`$,

```math
e^{ij\theta}h(\theta)
 =\tfrac12e^{i(n+j)\theta}+\tfrac12e^{i(j-n)\theta}.
```

The two components propagate through $`R_{n+j}`$ and $`R_{n-j}`$. Rotate back with $`e^{-ij\theta}`$ and take the imaginary part of the outer error. Subtraction brings in $`R_{n+j}-\bar R_{n-j}`$.

At fixed radii the large-order leading factor is $`(a/b)^n`$. Put $`L=\log(b/a)`$ and substitute both orders.

```math
e^{nL}(R_{n+j}-\bar R_{n-j})
 \longrightarrow e^{-jL}-e^{jL} .
```

Now we can ask why we chose $`j=1`$. For $`j=0`$ the limit is zero regardless of the radii. The two leading terms agree. Some low orders may still be solvable, but with the exponential weight we can afford, the inverses have no common bound at high orders.

At $`j=1`$ the limit already has a strict gap. This is the smallest positive integer choice. It connects directly to the second half of the proof. One extra turn of the contributions from the ring produces this reference mode. We have not proved that every other choice must fail. In particular, a degenerate derivative cannot rule out solutions of the nonlinear problem.

**One logical detail remains.** A nonzero limit controls sufficiently large $`n`$ only. A single zero denominator at low order could still block the nonlinear theorem. Monotonicity in Section 4 will handle every remaining order.

[↗ Background 10 · Two controls](background.en.md#lesson-10)

<a name="folio-13"></a>

## 4　What does the dangerous denominator look like?

Compare $`|R_j|^2`$ using [Nicholson's positive integral](https://dlmf.nist.gov/10.9.E30). The numerator and denominator share a factor $`\cosh(2jt)`$ in their integrands. Normalize the denominator's integrand to a probability density. The ratio is then the mean of

```math
D(t)=\frac{K_0(2b\sinh t)}{K_0(2a\sinh t)} .
```

This function strictly decreases. In fact $`q(x)=xK_1(x)/K_0(x)>x`$, and the differential equation gives $`q'=(q^2-x^2)/x>0`$. The logarithmic derivative of $`D`$ with respect to $`\log(\sinh t)`$ is $`q(2a\sinh t)-q(2b\sinh t)<0`$. Passing to the next order multiplies the density by a strictly increasing ratio of hyperbolic cosines and normalizes again. The mean strictly decreases. This gives $`|R_{n+1}|<|R_{n-1}|`$, enough to rule out degeneracy at every **fixed** order.

![The same gap before and after weighting, on different logarithmic vertical scales. The first 100 modes are computed. The dashed line is the analytic limit.](figures/ratios.en.png)

*The same gap before and after weighting, on different logarithmic vertical scales. The first 100 modes are computed. The dashed line is the analytic limit.*

Look at the tail on the left. Every value is nonzero, but the reciprocals have no common bound. Put $`L=\log(b/a)`$ into the [large-order asymptotics](https://dlmf.nist.gov/10.19.E2). They yield a more useful statement.

```math
e^{nL}R_{n+1}\to e^{-L},\qquad e^{nL}R_{n-1}\to e^L .
```

This tells us how much regularity to ask of the equation. Weight the outer error in mode $`n`$ by $`e^{nL}`$. The difference between the two rows stays uniformly away from zero. If the weight only reaches $`e^{n(L-\varepsilon)}`$, the remaining $`e^{n\varepsilon}`$ consumes any fixed polynomial margin.

So far we have only discussed the **derivative**. Nothing yet puts the true nonlinear trace in this weighted space. That has to come before the implicit function theorem.

[↗ Background 11 · Covariance](background.en.md#lesson-11)

<a name="folio-14"></a>

## 4.1　Why is real analyticity too little information?

A tempting shortcut runs as follows. Near the outer circle the field solves a constant-coefficient elliptic equation and is real analytic. Its restriction to an analytic curve is analytic too. Hence its Fourier coefficients decay exponentially. Where could this go wrong?

Grant analyticity along the circle for the moment. Try two examples with $`0<\eta<L`$.

```math
f(\theta)=\sum_{n\ge1}e^{-(L-\eta)n}e^{in\theta},\qquad
 h(\theta)=\sum_{n\ge1}e^{-Ln}e^{in\theta}.
```

Both are geometric series and exceedingly smooth on the real axis. Replace the angle by $`\theta+iy`$. The first series first runs into trouble at $`y=-(L-\eta)`$, the second at $`y=-L`$. Their widths differ by only $`\eta`$.

Inverting the wall equation of Section 3 for the first series requires coefficients of size $`e^{\eta n}`$. The second leaves a whole sequence of ones after weighting, which is not even square summable. Even extension into the **open** strip $`|y|<L`$ falls short. We need quantitative control up to its edges.

The precise requirement is $`\sum_n \langle n\rangle^{2s}e^{2L|n|}|F_n|^2<\infty`$, with $`\langle n\rangle=\sqrt{1+n^2}`$. This amounts to controlling the $`H^s`$ traces on both shifted lines. The two shifts multiply coefficients by $`e^{-nL}`$ and $`e^{nL}`$. After adding their squared norms the weight lies between $`e^{2L|n|}`$ and $`2e^{2L|n|}`$.

Sections 5 and 6 turn this complex-variable requirement into an estimate on a real cylinder. Working on the real interval $`0\le x\le2L`$ avoids guessing the first spatial singularity of a complex extension of the true field.

[↗ Background 14 · Strip width](background.en.md#lesson-14)

<a name="folio-15"></a>

## 5　Why put the outer wall in the middle?

We want the inner wall's $`n`$-th mode to vary freely while the corresponding variation on the outer wall is naturally smaller by $`e^{-nL}`$. Put $`T=2L`$. Use holomorphic coordinates on the real cylinder $`0\le x\le T`$.

```math
P_g(x+i\theta)=ae^{x+i\theta}(1+g(x+i\theta)),\qquad
 g(\xi)=\sum_n g_ne^{n\xi}.
```

Require $`H^s`$ traces at both ends, $`s\ge6`$. The physical inner wall sits at $`x=0`$, the test wall at $`x=L`$, and an auxiliary section at $`x=T`$. One mode grows exponentially to the right, its partner to the left. The endpoints control the worst size. By the midpoint, high frequencies from either end have travelled a distance $`L`$.

![Left, the available width peaks on the test wall. Right, on a logarithmic vertical scale, losing 0.01 in width costs a factor of nearly 3,000 at mode 800.](figures/band.en.png)

*Left, the available width peaks on the test wall. Right, on a logarithmic vertical scale, losing 0.01 in width costs a factor of nearly 3,000 at mode 800.*

Has one holomorphic function deprived our two walls of independent motion? Put $`u_n=\bar g_{-n},\ v_n=e^{2nL}g_n`$. Read off the coefficients of the real parts at the two positions for $`n>0`$.

```math
2h_n=u_n+e^{-2nL}v_n,\qquad 2e^{nL}l_n=u_n+v_n .
```

The denominator $`1-e^{-2nL}`$ in the change of coordinates has a uniform positive lower bound. Use output coordinates $`e^{nL}(\delta\mathcal F_n,\overline{\delta\mathcal F_{-n}})`$ and input coordinates $`(h_n,e^{nL}l_n)`$. The rows are $`(-Ce^{nL}R_{n+1},b)`$ and $`(-Ce^{nL}\bar R_{n-1},b)`$. Section 4 gives exactly the bounds for these matrices and their inverses.

This only handles the coordinates. The actual field equation also involves $`|P_g'|^2`$, costing one derivative. Where does it come back?

[↗ Background 13 · Conformal maps](background.en.md#lesson-13)

<a name="folio-16"></a>

## 6　Two shortcuts to avoid in the bandwidth proof

**The starting point.** First solve the physical problem with an outgoing condition on a fixed outer circle. Map a fixed annulus to the deformed one, agreeing with $`P_g`$ on the cylinder of interest and with the identity by the distant fixed circle. The displacement is small in $`W^{1,\infty}`$. The pulled-back gradient and mass coefficients depend analytically on shape in $`L^\infty`$. Perturbation of the inverse now works for weak solutions in $`H^1`$. Multiplying two arbitrary planar $`H^1`$ functions and assuming the product stays in $`H^1`$ would be an error.

This alone does not give $`H^s`$ regularity of the far trace $`Z=V(T,\cdot)`$. Equation (1) in the paper goes back to the inner wall. Use the Green identity for the regular interior background to express the scattered field by pairing the normal derivative of the total field with the fundamental solution. Source and observation curves are separated. The kernel is real analytic in both variables, allowing repeated observation-angle derivatives at the far end. We pair the weak normal trace at the inner wall with a smooth kernel. No unjustified high derivatives of a moving inverse map are needed.

**Identifying the solution.** Write $`V=(v+s_g[v])\circ P_g`$, $`C_g=|P'_g|^2`$ on the cylinder. Give mode $`n`$ the weight $`e^{|n|d(x)}`$, with $`d(x)=\min(x,T-x)`$. Take the supremum over $`x`$ first and then the square sum with weight $`\langle n\rangle^s`$. Call this space $`\mathcal B_s`$. The triangle inequality and Fourier convolution control multiplication, with $`C_g\in\mathcal B_{s-1}`$.

The positive inverse kernel of $`-\partial_x^2+n^2`$ with zero endpoint values is bounded by $`e^{-|n||x-y|}/(2|n|)`$. In the worst case $`d(x)-d(y)=|x-y|`$ uses all the exponential decay. The remaining $`1/|n|`$ restores the lost derivative.

```math
\int_0^T e^{|n|(d(x)-d(y))}
       \frac{e^{-|n||x-y|}}{2|n|}\,dy\le\frac{T}{2|n|}.
```

Keep the true low modes $`V_<`$ on the right. Solve only for the part $`W`$ at $`|n|>K`$. With $`E_>`$ the harmonic lift of the high end data and $`G_>`$ the high-mode zero-boundary inverse, equation (3) reads

```math
W=E_>Z+G_>\big(C_g(V_<+W)\big).
```

The base $`C_0`$ does not mix modes. Take $`K`$ large so $`\|G_>C_0\|<1/4`$, then shrink the shape ball so the change in the coefficient contributes less than $`1/4`$. This solves the weighted equation. We know only that the actual high modes solve the same equation in the unweighted space. But there the difference map also has norm at most $`\|C_g\|_\infty/(K+1)^2<1`$. The solutions agree. Modewise continuity carries equality to $`x=L`$.

We never inverted the low modes on the auxiliary annulus. Its possible interior resonances are harmless.

[↗ Background 14 · Strip width](background.en.md#lesson-14)

<a name="folio-17"></a>

## 6.1　How do we reduce an unbounded exterior to a finite ring?

Turn radiation into an operation on a circle. Put $`A=b^2/a`$ and use the artificial circle $`r_0=2A`$. Supply a trace $`f=\sum f_n e^{in\theta}`$ for the scattered wave. For finitely many modes we already know the exterior outgoing solution and its normal derivative.

```math
s_n(r)=f_n\frac{H_{|n|}^{(1)}(r)}{H_{|n|}^{(1)}(r_0)},\qquad
 s_n'(r_0)=\lambda_n f_n,\qquad
 \lambda_n=\frac{(H_{|n|}^{(1)})'(r_0)}{H_{|n|}^{(1)}(r_0)} .
```

The operator that converts values to normal derivatives is the Dirichlet-to-Neumann map $`\Lambda`$. Imposing it on the artificial circle incorporates the effect of the entire exterior. Imposing zero there would turn radiating space into a closed cavity.

How does it recognise outgoing waves? Write $`H=J+iY`$ and multiply numerator and denominator of $`H'/H`$ by $`\bar H`$. Its imaginary part is $`(JY'-J'Y)/|H|^2=2/(\pi r_0|H|^2)>0`$. Its real part is $`(\log|H|)'`$. The positive integral of Section 4 has negative derivative in radius, so this part is negative. Each sign has a separate job.

Only now pass to infinite sums. Fix a larger radius $`R'`$. Large-order asymptotics control the normalised ratio by $`C(r_0/r)^{|n|}`$ on $`[r_0,R']`$. One derivative costs at most an extra $`C(1+|n|)`$. In the square integral over radius we regain a factor $`1/(1+|n|)`$. Thus the following condition suffices for square integrable first derivatives in the outer ring.

```math
\sum_n(1+|n|)|f_n|^2<\infty ,
```

That explains the half derivative $`H^{1/2}`$ at the boundary. Normal differentiation costs one order, landing in the dual $`H^{-1/2}`$. Section 1.1 of the paper also passes to the limit in a Green representation of finite sums to verify radiation at infinity.

[↗ Background 03 · Far fields](background.en.md#lesson-03)

<a name="folio-18"></a>

## 6.2　Why do interior resonances cause no obstruction?

Work at the circular base. Subtract a known function carrying the prescribed inner value so the unknown $`u`$ has zero inner trace. Test the equation against $`\varphi`$ with zero inner trace as well. Integrate by parts and apply $`\Lambda`$ at the outer circle.

```math
a(u,\varphi)=
 \int(\nabla u\cdot\nabla\bar\varphi-u\bar\varphi)
 -\langle\Lambda u,\bar\varphi\rangle_{r=r_0}.
```

The brackets pair a normal derivative with a boundary value. For smooth functions this is integration along the outer circle. Sharing the two derivatives between the factors gives a weak formulation. It requires square integrability of only the first derivatives.

First set $`\varphi=u`$. Since $`\mathrm{Re}\lambda_n<0`$, adding $`2\int|u|^2`$ to the real part gives at least $`\int(|\nabla u|^2+|u|^2)`$. This is coercivity. It gives a bounded inverse for the modified operator.

Can we undo the addition? On a bounded annulus every bounded sequence in $`H^1`$ has a subsequence converging in $`L^2`$. The extra term acts through $`L^2`$ alone, so it is a compact perturbation. The Fredholm alternative here says that an invertible operator plus a compact perturbation retains a bounded inverse if its homogeneous equation has no nonzero solution. It turns surjectivity into a uniqueness check.

For the homogeneous problem take the imaginary part of $`a(u,u)=0`$. Every boundary mode has the same sign. Since $`\mathrm{Im}\lambda_n>0`$, every outer trace coefficient vanishes. The map $`\Lambda`$ gives zero normal derivative as well. Each radial ordinary differential equation has two zero initial data at one point. All solutions vanish.

Notice which problem we tested. It is the **annulus with an outgoing boundary condition**. Resonance inside the original disk at $`J_1(a)=0`$ does not interfere. Small changes of shape will perturb this already invertible operator.

[↗ Background 06 · Eigenvalues](background.en.md#lesson-06)

<a name="folio-19"></a>

## 6.3　Regularity in the two coordinate changes

Let $`X_g`$ be the coordinate change of Section 2.1 and $`B_g`$ its derivative matrix. Pull the integrals in the weak form back to the fixed domain. The area element picks up $`\det B_g`$ and each gradient an inverse transpose. The gradient and mass coefficients are

```math
A_g=(\det B_g)B_g^{-1}B_g^{-T},\qquad m_g=\det B_g .
```

Why $`L^\infty`$ coefficients? A typical integral satisfies $`|\int A_g\nabla u\cdot\nabla\bar\varphi|\le\|A_g\|_\infty\|\nabla u\|_2\|\nabla\varphi\|_2`$. Two square integrable gradients already use up the integrability available for the product. Another merely square integrable factor would break this estimate.

The shape has $`H^s`$ control at both ends, $`s\ge6`$. Even after one differentiation its Fourier series is absolutely summable. After the cutoff extension in the paper, $`B_g-I`$ is small in $`L^\infty`$. Matrix inversion is given by a convergent series and the determinant is a polynomial. The outer boundary is fixed. Applying $`(I+E)^{-1}=\sum_{j\ge0}(-E)^j`$ to the weak operator gives analytic dependence near the base point.

Next we want to read the field at $`P_g(T+i\theta)`$. We cannot simply compose the $`H^1`$ solution with a moving map and take $`s`$ derivatives. Look at the locations. The inner wall is near $`a`$, the evaluation points near $`A=b^2/a`$. They are a positive distance apart. Use an integral pairing the inner normal derivative with the fundamental solution. Derivatives at the target then fall on a kernel away from its singularity and on the known observation curve.

The question has changed from differentiating a rough solution to differentiating a propagation kernel between two separated locations. Why does only the inner normal derivative remain, and where does the minus sign come from?

[↗ Background 13 · Conformal maps](background.en.md#lesson-13)

<a name="folio-20"></a>

## 6.4　Set the normal direction once and check every sign

Fix $`\nu`$ pointing from the inner object $`H_g`$ into the air. Let $`G(X,Y)=iH_0^{(1)}(|X-Y|)/4`$, so $`(\Delta_Y+1)G=-\delta_X`$. For an exterior observer $`X`$, apply Green’s second identity to the outgoing solution $`s`$. At infinity the two terms cancel by radiation. Along the obstacle the outward normal of the exterior domain is $`-\nu`$. Thus

```math
s(X)=\int_{\partial H_g}\big[s(Y)\partial_{\nu_Y}G(X,Y)
 -G(X,Y)\partial_\nu s(Y)\big]\,ds_Y .
```

At the inner wall $`s=-v`$. Substituting just that leaves a term $`-v\partial_\nu G`$. Can we move the derivative from the kernel to $`v`$?

Yes, because $`X`$ lies outside the object. As a function of $`Y`$, the kernel has no singularity inside. The background $`v`$ is regular through the object. Applying the same identity in the interior gives $`\int v\partial_\nu G=\int G\partial_\nu v`$. Combining terms gives

```math
s(X)=-\int_{\partial H_g} G(X,Y)\partial_\nu(v+s)(Y)\,ds_Y.
```

Back on the cylinder, $`\partial_xP_g`$ points into the air at $`x=0`$ and has the same length as $`\partial_\theta P_g`$. Call that length $`h`$. Thus $`V_x=h\partial_\nu(v+s)`$ and $`ds=h\,d\theta`$. The two factors cancel. That accounts for the minus sign and the integration measure in equation (1) of the paper.

We use this formula for evaluation away from the wall. If the normal derivative starts as a weak trace, define it as a boundary functional by extending test functions. No classical normal derivative at every point is required at this step. The disk kernel in Section 10 uses a different normalisation. It absorbs the $`i/4`$ into the unknown density.

[↗ Background 08 · Layers](background.en.md#lesson-08)

<a name="folio-21"></a>

## 6.5　One derivative in each factor. What can go wrong with multiplication?

Isolate a point from Section 6.3. On a planar domain suppose $`u`$ and its two first weak derivatives are square integrable. This means $`u\in H^1`$. Weak derivatives are derivatives that integration by parts can detect. Even without pointwise differentiation, we may use $`v_j`$ as a weak derivative if $`\int u\,\partial_j\varphi=-\int v_j\varphi`$ for every smooth compactly supported test function.

On an interval one may be used to multiplying such functions freely. Integrate the derivative along the interval and Cauchy–Schwarz bounds the change in height. What goes wrong in two dimensions?

On the unit disk put $`r=|X|`$, $`t=\log(e/r)`$ and $`u=t^{1/3}`$. It is unbounded near the centre. With $`r=e^{1-t}`$, however, the area element $`r\,dr`$ supplies exponential decay, so $`u`$ is square integrable. How about its first derivatives?

```math
\int |\nabla u|^2\,dX
 =\frac{2\pi}{9}\int_1^\infty t^{-4/3}\,dt <\infty,\qquad
 \int |\nabla(u^2)|^2\,dX
 =\frac{8\pi}{9}\int_1^\infty t^{-2/3}\,dt=\infty .
```

There is no missing weak derivative term at the centre. Remove a disk of radius $`\epsilon`$ and integrate by parts once. The boundary term is bounded by a constant times $`\epsilon\log^{2/3}(e/\epsilon)`$, which tends to zero. Even if our factors are two copies of the very same $`H^1`$ function, its square can fall outside $`H^1`$.

Now examine the proof. If the second factor $`a`$ and its first derivatives are essentially bounded, written $`a\in W^{1,\infty}`$, we have

```math
\|\nabla(au)\|_2\le
 \|a\|_\infty\|\nabla u\|_2+\|\nabla a\|_\infty\|u\|_2 .
```

The coordinate displacement has precisely this kind of control. In the weak form, the two field gradients are already square integrable. The matrix between them only needs to be essentially bounded. The other multiplication in Section 6 takes place in an angularly weighted space. [Section 7.4 of the undergraduate reader](college.en.md) handles it by convolution. The two steps use different estimates.

[↗ Background 12 · Norms](background.en.md#lesson-12)

<a name="folio-22"></a>

## 7　Save flux conservation for the last number

For the mean mode both walls share a real relative change $`g_0`$. The constant imaginary direction is an angular gauge at the base point and has been fixed. The Wronskian gives $`R_1=C/b\in\mathbb R`$. Equation (5) becomes $`b(1-R_1^2)g_0`$, just enough to handle the real part. Write $`\Pi`$ for projection away from the imaginary mean. We have a bounded real Banach-space isomorphism for the shape derivative of $`\Pi\mathcal F`$.

Apply the implicit function theorem to get $`g=\mathcal G(v)`$. This already solves the nonlinear projected equation throughout a neighbourhood. We are left with

```math
\mathcal F=ic,\qquad V(L,\theta)=icJ_1'(b)e^{i\theta},\qquad c\in\mathbb R .
```

Why couldn't we have used energy to rule out the whole construction? A source-free shell gives a single net flux of zero. Local inflow and outflow could easily balance.

![One example of cancellation and one hypothetical residual with the reference derivative. The proof only needs a nonzero coefficient in the total flux.](figures/balance.en.png)

*One example of cancellation and one hypothetical residual with the reference derivative. The proof only needs a nonzero coefficient in the total flux.*

We have now confined the outer trace to one real line. Multiply the cylinder equation by $`\bar V`$, integrate and take imaginary parts. Volume terms are real, the inner trace vanishes and the outer term gives

```math
0=-c\,J'_1(b)\,\mathrm{Re}\int_0^{2\pi} e^{-i\theta}V_x(L,\theta)\,d\theta .
```

At the base point the factor multiplying $`-c`$ is $`2\pi b[J'_1(b)]^2>0`$. Continuity preserves its sign nearby. Hence $`c=0`$. One integral cannot distinguish infinitely many arbitrary errors. On the last remaining line it is enough.

**We have used no small disks yet.** The local solution now accepts an open ball of backgrounds. That makes it possible to turn wave synthesis into a design problem with a tolerance.

[↗ Background 16 · Flux](background.en.md#lesson-16)

<a name="folio-23"></a>

## 7.1　How can discarding one equation help solve all of them?

Try a finite-dimensional example first. Suppose we ask for $`x-v=0`$ and $`y(x-v)=0`$. The second condition is redundant. Replace it by $`y(x-v)+10^{-30}=0`$. The first equation now makes the second impossible. A missing direction in the derivative alone cannot decide between the two situations.

Here a nonlinear identity provides an exact test. Separate the three questions it takes to use it.

**Which errors does the derivative cover?** The projection $`\Pi`$ deletes just the imaginary part of mode zero. Each nonzero pair of modes has four real controls. Mode zero has one. The derivative maps them bijectively to the projected space. Bounded inversion includes a bound uniform over all modes.

**Can we solve the true projected equation?** Put $`\mathcal R=\Pi\mathcal F`$, $`D=D_g\mathcal R(0,v_0)`$. Try $`g\mapsto g-D^{-1}\mathcal R(g,v)`$. Its shape derivative vanishes at the base point, so on a small ball the derivative norm is below $`1/2`$. For nearby $`v`$ the displacement of the centre is less than half the radius. The map stays in the ball. The limit solves $`\mathcal R=0`$ exactly and is locally unique for each $`v`$.

**Could the remaining equation miss by a tiny amount?** Every iteration uses a true scattering solution. The divergence identity already holds before we know the final $`c`$. Consequently $`0=-cK(g,v)`$. Since $`K(0,v_0)>0`$, take $`K\ge K(0,v_0)/2`$ nearby. Even $`10^{-30}`$ cannot remain.

Conservation alone cannot establish surjectivity earlier in the argument. It gives a single integral. Only after we have confined the possible outer errors to that one dimension can the integral settle it.

[↗ Background 15 · Implicit maps](background.en.md#lesson-15)

<a name="folio-24"></a>

## 8　Work backwards to a cosine and then to a radius

Put disk centres $`y_j=R e(\theta_j)`$ on a circle, where $`e(\theta)=(\cos\theta,\sin\theta)`$ and $`\theta_j=2\pi j/N`$. After removing a common factor, propagation from a distant disk to a fixed point $`X=r e(\vartheta)`$ contributes the phase $`e^{-ie(\theta_j)\cdot X}`$. What should we multiply it by?

```math
\int_0^{2\pi}e^{i\theta}e^{-ie(\theta)\cdot X}\frac{d\theta}{2\pi}
 =-iJ_1(r)e^{i\vartheta}.
```

The extra turn in the left-hand side is exactly the turn that separated the two propagation orders in Section 3. We want $`e^{i\theta_j}`$. The arriving plane wave supplies $`e^{i\phi_j}`$ with $`\phi_j=R\cos\theta_j`$.

An active source could apply $`e^{i(\theta_j-\phi_j)}`$ directly. A passive disk only lets us set a positive real strength at leading order. Take the real part of the desired multiplier and add 2. Now expand $`h_j=2+\cos(\theta_j-\phi_j)`$ against the arriving wave.

```math
h_je^{i\phi_j}
 =2e^{i\phi_j}+\tfrac12e^{i\theta_j}+\tfrac12 e^{i(2\phi_j-\theta_j)} .
```

![The ticks at 56 sample sites give the weight as a function of phase error, plotted at right. A tick is a weight. Disk radii require a separate calculation.](figures/array.en.png)

*The ticks at 56 sample sites give the weight as a function of phase error, plotted at right. A tick is a weight. Disk radii require a separate calculation.*

We get our term at half strength and two extra terms to estimate in Section 11. A disk's mean mode responds roughly as $`-i\pi/(2\log(1/\rho_j))`$, and propagation costs $`R^{-1/2}`$. Asking each disk to contribute on the scale $`Mh_j/N`$ gives (6) in the paper.

```math
\rho_j=\exp\!\left(-\frac{\pi N}{2M\sqrt R\,h_j}\right).
```

This designs one disk at a time. Do we still get the desired wave when each disk illuminates all the others?

[↗ Background 19 · Logarithms](background.en.md#lesson-19)

<a name="folio-25"></a>

## 8.1　Separate illumination, scattering and travel phase

Starting with $`2+\cos(\theta_j-R\cos\theta_j)`$ makes it look like a fortunate guess. Work backwards from the observer.

**Travel.** Fix an observation point $`X`$ in a ball of fixed size. Write $`e_j=e(\theta_j)`$. Factor a difference of squares.

```math
|R e_j-X|-(R-e_j\cdot X)
 =\frac{|X|^2-(e_j\cdot X)^2}{|R e_j-X|+R-e_j\cdot X}.
```

The denominator grows like $`R`$ and the numerator is bounded. The directional factor of propagation is therefore $`e^{-i e_j\cdot X}`$. It changes with $`X`$. A single prefactor independent of $`X`$ per disk could work throughout a region.

**Illumination.** The disk first receives $`p(y_j)=e^{iR\cos\theta_j}`$. To replace this phase by one turn around the ring, the ideal complex multiplier would be $`e^{i\theta_j}\overline{p(y_j)}`$. A tiny disk gives us just one positive real control at leading order. Keep the real part and add a positive constant. In the language of two-wave interference this becomes

```math
h_j=1+\tfrac12|e^{i\theta_j}+p(y_j)|^2 .
```

Positivity is automatic. Each disk needs a single real instruction. The expansion in Section 8 shows all the waves this instruction generates. It is the algebra of holographic recording. We do not need an actual target beam for illumination.

**The disk’s own turn.** The leading mean response of a tiny disk also contributes $`-i`$. Long-range propagation supplies a common factor $`\sqrt{2/\pi}\,e^{i(R-\pi/4)}`$. Both are shared by every disk and affect the overall normalisation. Restore the $`-i`$ from angular integration in Section 11 and the minus sign in $`\lambda`$ is accounted for.

[↗ Background 17 · Modulation](background.en.md#lesson-17)

<a name="folio-26"></a>

## 8.2　Which of four adjustable parameters comes first?

Let $`M`$ set the synthesis scale. $`N`$ counts disks, $`R`$ is the radius of the ring of centres and $`\rho_j`$ is the radius of disk $`j`$. First treat $`\rho_j`$ as unknown. Find the response demanded by propagation in two dimensions, then solve for $`\rho_j`$ as in Section 8. The remaining parameters $`R,N,M`$ face several competing requirements.

**1. Keep disks separate.** Nearest centres are $`2R\sin(\pi/N)`$ apart. If $`R`$ stays fixed while we add disks, the interaction between neighbours gets closer to the logarithmic singularity. Take $`R=cN`$ for a fixed $`c>0`$. The nearest distance tends to $`2\pi c`$.

**2. Weaken individual responses.** The required outgoing scale per disk is $`M\sqrt R/N`$. If $`R`$ grows like $`N^2`$, this will not tend to zero. For $`R=cN`$ the scale is $`M\sqrt{c/N}`$ at fixed $`M`$. Since $`1\le h_j\le3`$,

```math
0<\rho_j\le\exp\!\left(-\frac{\pi\sqrt N}{6M\sqrt c}\right).
```

Thus $`N\max_j\rho_j`$ decays faster than every fixed inverse power. It will pay for the error in Section 10 when replacing kernels between distinct rims by values at centres.

**3. Keep fast frequencies from masquerading as slow ones.** With the shift of width 1 used in Section 11, we want $`2c\sinh 1<1`$. The choice $`c=1/5`$ gives ample margin. Optimality is unnecessary.

**4. The direct plane wave is still present.** To reduce its share relative to the synthesised wave we need large $`M`$. But letting $`M`$ grow arbitrarily with $`N`$ could destroy the radius bound above. The order is now clear. Use the tolerance from the two-wall argument to choose $`M`$ first. Then choose a sufficiently large finite $`N`$ at that fixed $`M`$.

[↗ Background 19 · Logarithms](background.en.md#lesson-19)

<a name="folio-27"></a>

## 8.3　Which input would make the disks interfere most strongly?

A wave turns through an extra angle on the way from one disk to another. Tiny differences in path length accumulate over many disks. If successive contributions cancel, there is little to fear. But an estimate for arbitrary inputs must allow initial phases deliberately chosen to undo the travel phases.

Number the disks. Give disk $`j`$ the coefficient $`u_j=e^{2\pi imj/N}`$. What reaches disk $`k`$? Write $`l=k-j`$ modulo $`N`$ and factor out the phase at the receiver.

```math
u_j=u_k e^{-2\pi iml/N},\qquad
 (\mathbf A_N u)_k=u_k\sum_{l=1}^{N-1}H_0^{(1)}(d_l)e^{-2\pi iml/N}.
```

The multiplier is the same at every receiver. Let $`m`$ run from 0 to $`N-1`$. These vectors form an orthogonal basis since each cross inner product sums a geometric progression. In mean square, the energy in each mode is multiplied by the squared modulus of its multiplier and the energies add. To find the worst input, it suffices to look for the largest modulus.

The chord length $`l`$ steps from disk zero is $`d_l=2R\sin(\pi l/N)`$. When $`N`$ is a multiple of five, try $`m=N/5=R`$. Expand the sine at the origin.

```math
d_l-\frac{2\pi ml}N
 =-\frac{\pi^3}{15}\frac{l^3}{N^2}
   +O\!\left(\frac{l^5}{N^4}\right).
```

The linear term has vanished. The index $`l`$ must reach the scale $`N^{2/3}`$ before the residual phase can turn by an appreciable angle. Over that range even the sum of the amplitudes $`l^{-1/2}`$ alone is of order $`N^{1/3}`$.

This calculation motivates a place to split the sum. The linear phase might cancel elsewhere and the complete sum might undergo further cancellation. The next section gives an upper bound valid for every integer $`m`$, including arrays whose size is not divisible by five.

[↗ Background 20 · Cancellation](background.en.md#lesson-20)

<a name="folio-28"></a>

## 9　Can we bound the worst possible interference?

Centre distances depend only on index differences. Set the diagonal to zero and write the interactions between centres as a circulant matrix $`\mathbf A_N`$. The discrete Fourier transform diagonalises it unitarily. To control arbitrary inputs we must bound, uniformly in $`m`$,

```math
\sum_{l=1}^{N-1} H_0^{(1)}(d_l)e^{-2\pi i ml/N},
 \qquad d_l=2R\sin(\pi l/N),\qquad R=N/5 .
```

Taking absolute values gives a sum of order $`\sqrt N`$ from $`\sum l^{-1/2}`$ on the first half-circle. That would use up the entire $`N^{-1/2}`$ gained from the small disks. To control repeated scattering we need the phase.

![For 64 to 65,536 disks, the absolute row sum and spectral norm are both divided by the square root of N. The power bound comes from a separate oscillatory-sum proof.](figures/ring.en.png)

*For 64 to 65,536 disks, the absolute row sum and spectral norm are both divided by the square root of N. The power bound comes from a separate oscillatory-sum proof.*

On this half-circle the Hankel expansion has summable errors $`O(d_l^{-3/2})`$. The phase of the leading term is $`\varphi_l=d_l-2\pi ml/N`$. The nearest $`N^{2/3}`$ terms cost $`O(N^{1/3})`$ in absolute value. Use doubling blocks $`P\le l<2P`$ for the rest.

The increments $`\Delta_l=\varphi_{l+1}-\varphi_l`$ are monotone with bounded range. The absolute difference of successive increments is $`4d_{l+1}\sin^2(\pi/(2N))`$, of order $`P/N^2`$. At most $`O(1+\eta N^2/P)`$ increments come within $`\eta`$ of $`2\pi\mathbb Z`$. On the remaining intervals use

```math
e^{i\varphi_l}=\frac{e^{i\varphi_{l+1}}-e^{i\varphi_l}}{e^{i\Delta_l}-1}
```

and sum by parts. The reciprocal denominator has real part $`-1/2`$ and imaginary part $`-\tfrac12\cot(\Delta_l/2)`$, monotone on each interval. Its endpoints and total variation cost $`O(1/\eta)`$. Balancing the two costs with $`\eta=\sqrt P/N`$ gives $`O(N/\sqrt P)`$ on every unweighted subinterval. Another summation by parts with the decreasing amplitude gives $`O(N/P)`$. Sum the doubling blocks from $`N^{2/3}`$ and reverse the other half-circle. The bound is $`O(N^{1/3})`$ for every $`m`$.

[↗ Background 20 · Cancellation](background.en.md#lesson-20)

<a name="folio-29"></a>

## 9.1　What cancels in the two summations by parts?

Examine one block of Section 9. With a turn of $`\pi/2`$ per step we come back after four steps. A small turn $`\eta`$ takes about $`2\pi/\eta`$ steps for a full turn. The geometric sum over any segment has modulus at most $`2/|1-e^{i\eta}|`$, of order $`1/\eta`$. The chords here change length, so the turn varies. Can we keep this estimate?

**First use a moving denominator.** Set $`z_l=e^{i\varphi_l}`$ and $`c_l=1/(e^{i\Delta_l}-1)`$. Expand $`z_l=c_l(z_{l+1}-z_l)`$ term by term. Collect the two adjacent occurrences of each interior $`z_l`$.

```math
\sum_{l=u}^v z_l =
 c_v z_{v+1}-c_u z_u+\sum_{l=u+1}^v(c_{l-1}-c_l)z_l .
```

If $`\Delta_l`$ is monotone and stays in $`[\eta,2\pi-\eta]`$, the numbers $`c_l`$ move in one direction along a vertical line. The last sum has modulus at most the length of this segment. No matter how many indices lie on it, the cost is $`O(1/\eta)`$. At a multiple of $`2\pi`$ one must break the segment. This explains the preliminary count near these points.

**Then put the amplitudes back.** Let $`S_l=\sum_{j=u}^l z_j`$. Now substitute $`z_l=S_l-S_{l-1}`$ and take $`a_l=d_l^{-1/2}`$. These amplitudes decrease on the first half of the ring. We get

```math
\left|\sum_{l=u}^v a_l z_l\right|
 \le \max_l|S_l|\!\left(a_v+\sum_{l=u}^{v-1}(a_l-a_{l+1})\right)
 =a_u\max_l|S_l|.
```

That is why we need an estimate on **every subinterval**. We use the sums $`S_l`$ stopped at intermediate indices. Even perfect cancellation at the end of the whole block would allow the first half to win once the terms receive unequal weights.

[↗ Background 20 · Cancellation](background.en.md#lesson-20)

<a name="folio-30"></a>

## 10　How does the centre calculation enter an exact equation?

Check the spaces carefully here. Each disk has a circumference and a density whose mean is only one of its modes. Parametrise that circumference by $`Y_j(t)=y_j+\rho_j e^{it}`$, with the plane identified with the complex numbers. Given the arriving field $`f`$ near the disks, solve for all the densities $`\mu_j`$ using the kernel $`H_0^{(1)}`$ and angular mean measure.

```math
W_N[f](X)=\sum_j\int_0^{2\pi}
 H_0^{(1)}(|X-Y_j(t)|)\mu_j(t)\frac{dt}{2\pi},
 \qquad W_N[f]|_{\partial B_N}=-f .
```

Let $`\mathsf S`$ take the density to the trace, $`\mathsf D`$ denote self-interaction and $`\mathsf P`$ project to the disk averages. The exact splitting is

```math
\mathsf S=\mathsf D+\mathbf A_N\mathsf P+\mathsf E,\qquad
 \|\mathsf E\|\le CN\rho,\quad \rho=\max_j\rho_j.
```

Use the root mean square over disks and map $`L^2`$ to $`H^1`$ on each circle. A uniform positive separation means that replacing a cross kernel by its centre value costs $`O(\rho)`$ per block, including one observation-angle derivative. On each circle self-interaction preserves the constant and mean-zero spaces. The constant multiplier is $`-iN/(M\sqrt R h_j)+O(1)`$. The leading nonconstant kernel is $`(2i/\pi)\log|1-e^{it}|`$ with multipliers $`-i/(\pi|n|)`$ for $`n\ne0`$. This gives a bounded inverse between the indicated spaces on the mean-zero part. In particular,

```math
\|\mathsf D^{-1}\mathsf P\|=O_M(N^{-1/2}),\qquad
 \|\mathsf D^{-1}(I-\mathsf P)\|=O(1).
```

It would be a mistake to treat all of $`\mathsf D^{-1}`$ as small. We get the small factor precisely because the output of $`\mathbf A_N\mathsf P`$ is still constant on each disk. Applying the inverse self-interaction leaves a perturbation of size $`O_M(N^{-1/6})+O(N\rho)`$. A Neumann series solves the full boundary equation.

The mean density error in (9) is $`O_M(N^{-2/3})`$, the size $`N^{-1/2}`$ of the leading term times $`N^{-1/6}`$. Summing and propagating back to the central ball costs $`O(N/\sqrt R)`$. This leaves a field error $`O_M(N^{-1/6})`$. All three exponents use the same normalisation.

[↗ Background 08 · Layers](background.en.md#lesson-08)

<a name="folio-31"></a>

## 10.1　Does the error grow by the disk count or by its square root?

One reader reports $`N^{-1/6}`$, another $`N^{-2/3}`$. Both may be right. Let $`e_j`$ be the error in the mean density on disk $`j`$, and set $`\|e\|_{\rm av}=(N^{-1}\sum_j|e_j|^2)^{1/2}`$. Section 10 gives

```math
\|e\|_{\rm av}\le C_M N^{-2/3}.
```

Multiply by $`\sqrt N`$ to get the ordinary Euclidean bound $`\|e\|_2\le C_M N^{-1/6}`$. These two statements say the same thing. Neither promises an error below $`C_MN^{-2/3}`$ on **each** disk. If just one disk contributes an error, it can take up the entire Euclidean norm.

Now estimate the error at the centre. Fix a point $`X`$. Arrange the propagation coefficients in a row $`a_j(X)=H_0^{(1)}(|X-y_j|)`$. Each entry has modulus at most $`C_A/\sqrt R`$. Cauchy–Schwarz gives

```math
\left|\sum_j a_j e_j\right|
 \le\|a\|_2\|e\|_2
 \le C_A\sqrt{N/R}\ \sqrt N\,\|e\|_{\rm av}
 \le C_{M,A}N^{-1/6}.
```

Here $`R=N/5`$. This bound works even if every error arrives in exactly the same direction. Why did Section 9 work so hard for cancellation? Here an **already small** error travels only once. Disk interactions repeat. We had to reduce the worst possible gain per round below one first.

There is one additional contribution. Real sources lie on circumferences at distance at most $`\rho`$ from their centres. On the central ball the propagation kernel has gradient $`O_A(R^{-1/2})`$ in the source variable. Against a zero-mean density we may subtract the kernel at the disk centre first, gaining a factor $`\rho`$. Its exponential decay in Section 8.2 beats every fixed power of the disk count.

[↗ Background 12 · Norms](background.en.md#lesson-12)

<a name="folio-32"></a>

## 11　What survives the trip back to the centre?

Start with the two fast terms from Section 8. After propagation and continuous angular averaging, the first gives $`2J_0(|Re_x-X|)`$ and the last has modulus at most $`|J_1(|2Re_x-X|)|/2`$. Both are $`O_A(R^{-1/2})`$ on a fixed central ball. This includes the contributions from the two ends of the horizontal diameter, where the phase turns slowly.

Sampling leaves every multiple of $`N`$ in the Fourier series. Shift the angular integral to imaginary part $`1`$ or $`-1`$ to bound its coefficients by $`C_A e^{2R\sinh1-|m|}`$. The sum over nonzero multiples is bounded by $`C_A e^{-N+2R\sinh1}/(1-e^{-N})`$. With $`R=N/5`$ this is exponentially small. In general the sampling error is nonzero.

![Magnitude of the equally spaced angular average on one scale. Dashed circles mark the first two theoretical roots. The counts refer to quadrature directions only.](figures/design.en.png)

*Magnitude of the equally spaced angular average on one scale. Dashed circles mark the first two theoretical roots. The counts refer to quadrature directions only.*

Write $`K_N f=W_N[f]|_{B_{4A}}`$. The leading outgoing coefficient is $`\gamma_H=\sqrt{2/\pi}e^{-i\pi/4}`$. The $`-i`$ of the mean response and the $`-i`$ of the angular integral give a minus sign. Our term also carries a factor $`1/2`$. Thus

```math
\lambda=-M\gamma_H e^{iR}/2,\qquad
 \left\|\frac{p+K_Np}{\lambda}-v_0\right\|_{\mathcal V}
 \le C_A/M+C_{M,A}N^{-1/6}.
```

The first error comes from the original plane wave divided by $`\lambda`$. Increasing the disk count alone cannot make it small. Choose $`M`$ large first, hold it fixed and then choose a finite $`N`$. Otherwise we lose control of the constant depending on $`M`$ in the second term.

We can now offer an acceptable input to the local wall rule. The trouble is that putting in the object changes that input.

[↗ Background 17 · Modulation](background.en.md#lesson-17)

<a name="folio-33"></a>

## 11.1　How can a fast oscillation look constant in samples?

A camera takes four pictures per revolution of a turntable. If a pointer spins exactly once between pictures, it always points to the right in the photos. Signal processing calls this **aliasing**. Here the cameras are the disk centres, the sampling times are angles, and the pointer is $`e^{im\theta}`$.

Let $`f(\theta)=\sum_m c_me^{im\theta}`$ be a term to be averaged. Start with a finite sum. Average at the $`N`$ directions and interchange summations. A geometric progression selects precisely the following frequencies.

```math
\frac1N\sum_{j=0}^{N-1}e^{2\pi imj/N}
 =\begin{cases}1&N\mid m,\\0&N\nmid m,\end{cases}
 \quad
 \frac1N\sum_j f(\theta_j)-c_0=\sum_{l\ne0}c_{lN}.
```

For $`f=e^{iN\theta}`$ the integral average is 0 and the sample average is 1. If we change the function to the new $`e^{iN\theta}`$ whenever we increase $`N`$, the error stays equal to 1. In our array $`R=N/5`$ changes too. Sample density alone needs an additional argument.

Why use a complex angle? In the integral for $`c_m`$ take $`\theta=u-i`$ when $`m>0`$. The factor $`e^{-im\theta}`$ now has modulus $`e^{-m}`$. In the intervening rectangle the vertical sides cancel by periodicity. We pay for the possible growth of the other factor. Even $`e^{2iR\cos\theta}`$ grows to at most $`e^{2R\sinh1}`$. For $`m<0`$ shift the other way. This also establishes the absolute convergence needed for the interchange above.

**Try the first possible impostor.** For $`m=N`$ the exponent is $`-(1-0.4\sinh1)N`$, about $`-0.530N`$. Each further multiple costs another $`N`$ in the exponent. This estimates the sampling error. Disk interactions, the continuous angular average and the remaining incident wave all have separate errors. Only the sampling estimate here is exponentially small.

[↗ Background 20 · Cancellation](background.en.md#lesson-20)

<a name="folio-34"></a>

## 12　Does the design survive a change at the centre?

Fix a trial shape $`g`$. The disks receive $`p`$ plus the central scattered wave. The background near the centre is $`p`$ plus the wave scattered by the disks. We have to solve for both at once.

![Follow the plane wave from the left and the feedback from the right. The array receives the central outgoing wave as well as the plane wave. Arrows show dependencies, with only part of the array drawn.](figures/roundtrip.en.png)

*Follow the plane wave from the left and the feedback from the right. The array receives the central outgoing wave as well as the plane wave. Arrows show dependencies, with only part of the array drawn.*

Let $`v_f=(p+K_Np)/\lambda`$ and call the normalised central background $`v`$. The actual outgoing wave from the centre is $`\lambda s_g[v]`$. Linearity of the disk response gives

```math
T_g v=K_Ns_g[v],\qquad v=v_f+T_gv .
```

There is a restriction hidden in the notation. The inputs to $`K_N`$ are functions near the distant disks. We may send the outgoing field $`s_g[v]`$, defined outside the inner wall. Our background $`v`$ only lives on the central ball. We cannot evaluate it at the array.

Equation (2) bounds the $`C^1`$ norms of $`s_g[v]`$ and its first shape derivative near the disks by $`O(R^{-1/2})`$ for unit inputs. Equation (9) bounds the trip back to the ball. Throughout our ball of shapes,

```math
\tau=\sup_g\max(\|T_g\|,\|D_g T_g\|)=O_M(R^{-1/2}).
```

Take $`\tau<1/2`$, giving $`v(g)=(I-T_g)^{-1}v_f`$. A small value need not mean a small slope. Try $`\varepsilon\sin(x/\varepsilon^2)`$. Here we have also bounded the derivative. Implicit differentiation gives

```math
D_gv=(I-T_g)^{-1}(D_gT_g)v,\qquad
 \|D_gv\|\le4\tau\|v_f\| .
```

Shrink the neighbourhood of backgrounds so that $`\mathcal G`$ maps it inside the shape ball of half the radius. Leave slack in the choices of $`M,N`$, then increase finite $`N`$ enough to keep $`v(g)`$ in that neighbourhood and $`4\tau\|v_f\|\sup\|D\mathcal G\|<1/2`$. Thus $`g\mapsto\mathcal G(v(g))`$ has an exact fixed point. The small-gain idea from control theory has become an explicit inequality between operator norms.

[↗ Background 23 · Feedback](background.en.md#lesson-23)

<a name="folio-35"></a>

## 12.1　Could we solve the two coupled problems in reverse order?

Draw two connections. One takes central scattering to the array. The other brings disk scattering back to the centre. One round trip changes the background you started with. Under suitable gain bounds another step brings you closer to the answer. This is an instance of **feedback** in control theory. The iterations occur in the calculation. Nobody moves obstacles during the experiment.

Freeze the shape. If one round trip is $`T`$ with $`\|T\|\le1/4`$, try $`v_f+Tv_f+T^2v_f`$. Check the equation by multiplying by $`I-T`$ and subtracting the desired $`v_f`$. Only $`-T^3v_f`$ remains. The entire omitted tail is bounded by

```math
(4^{-3}+4^{-4}+\cdots)\|v_f\|=\tfrac1{48}\|v_f\|.
```

The infinite series accounts for every return. But once the shape changes, $`T`$ also changes. The derivative estimate in Section 12 controls precisely this dependence.

**We could let the background pick the walls first.** Use $`v`$ as the unknown. It determines $`\mathcal G(v)`$ automatically, so we can connect the two paths directly.

```math
\mathcal T(v)=v_f+T_{\mathcal G(v)}v,\qquad
 \|D\mathcal T(v)\|\le\tau\big(1+\|D\mathcal G(v)\|\|v\|\big).
```

The first term comes from changing the wave in transit. The second comes from simultaneously changing the object that scatters it. Take a closed ball $`\|v-v_0\|\le r`$ within the neighbourhood for wall selection. Arrange $`\|v_f-v_0\|<r/2`$ and then $`\tau(\|v_0\|+r)<r/2`$. Every iterate stays in the ball. Decrease $`\tau`$ enough that the derivative bound is below one. Distances between two inputs shrink at each round.

Both orders give the same coupled equations. This cross-check accounts for three estimates separately. We need the background error, the round-trip decay and the rate at which the response changes when we change the shape.

[↗ Background 23 · Feedback](background.en.md#lesson-23)

<a name="folio-36"></a>

## 13　Put the apparatus back into the original problem

With the fixed point $`g_*,v_*`$ in hand, define

```math
s_c=\lambda s_{g_*}[v_*],\qquad W=W_N[p+s_c],\qquad U=p+s_c+W.
```

**Check the centre.** The feedback equation gives $`p+W=\lambda v_*`$ on the central ball. This starts as an $`L^2`$ identity and becomes pointwise by continuity. Hence $`U=\lambda(v_*+s_{g_*}[v_*])=0`$ on both central walls. We identified the background using $`p+W`$, a regular solution throughout the ball, including the interior of the central object.

**Check the disks and infinity.** On every disk boundary the exact integral equation gives $`W=-(p+s_c)`$. At infinity both $`s_c`$ and $`W`$ are outgoing. Only $`p`$ is incident. The normalisation $`\lambda`$ has changed neither the physical amplitude nor the number of incident waves.

**Check regularity.** The outer curve is inside the strip of holomorphy of $`P_g`$, so it is real analytic. At the inner end we only started with Sobolev regularity. But $`v_*=(p+W)/\lambda`$ now extends regularly to the larger ball $`B_{5A}`$. Holding this background fixed, set $`v_\alpha(X)=e^{i\alpha}v_*(e^{-i\alpha}X)`$. Rotation covariance and uniqueness for the local problem give

```math
\mathcal G(v_\alpha)(\xi)=g_*(\xi-i\alpha).
```

The left side is real analytic in $`\alpha`$, so derivatives of order $`j`$ on the right have norm at most $`Cj!r^{-j}`$. Mode $`n`$ picks up $`(-in)^j`$. Multiply the norm bounds by $`\epsilon^j/j!`$ and sum to obtain an extra exponential weight for $`0<\epsilon<r`$. The inner wall is real analytic too. This argument never requires the rotated input to solve the feedback problem for the original array.

**Switch walls.** Small deformations preserve embedded, strictly nested central curves. The fixed, finite collection of disks has positive radii and positive separations. Both exteriors are connected. Restrict $`U`$ to the exterior of the larger obstacle. It still meets every requirement, so the two scattered waves agree exactly in the far region. The change $`X=kQ^Tx`$ with $`Qe_x=d`$ restores the prescribed $`k,d`$.

The solution treats infinitely many Fourier modes together while the disk count is finite. The proof does not provide a fabrication table. Numerically finding two dark rings would leave the exact boundary conditions to be proved.

[↗ Background 24 · Quantifiers](background.en.md#lesson-24)

<a name="folio-37"></a>

## 13.1　What exactly does the last rotation buy us?

Suppose only that $`g_*(i\theta)`$ has six square-integrable derivatives. Even sixty would not guarantee a convergent Taylor expansion. We have to recover information about all orders. Watch what happens to the shape function when we shift the angular parameter.

**First rotate the central part of the experiment.** After counterclockwise rotation by $`\alpha`$, the position at angle $`\theta`$ corresponds to the old angle $`\theta-\alpha`$. Multiplication by the rotation factor cancels the change in the reference coordinate.

```math
e^{i\alpha}P_{g_*}(\xi-i\alpha)
 =ae^\xi(1+g_*(\xi-i\alpha)).
```

The constant mode stays put. Multiplying the field by the same phase keeps the reference wave fixed in $`e^{i\alpha}v_0(e^{-i\alpha}X)`$. Radiation, both zero traces and the small neighbourhood are preserved. The identity in Section 13 thus uses local uniqueness for the prescribed background problem.

**Next transfer analyticity in the angle.** The regular background $`v_*`$ is defined on a ball with a positive margin beyond the one needed to choose the walls. Analyticity of the solution and a finite cover of the smaller closed ball give a uniform small complex neighbourhood in the rotation parameter. Thus $`\alpha\mapsto v_\alpha`$ is analytic in $`L^2`$, and composition with the wall-selection map is real analytic.

**Finally read off the wall frequencies.** Differentiate at $`\alpha=0`$ and take Fourier coefficients at the inner end. The endpoint trace satisfies

```math
\left(\sum_n\langle n\rangle^{2s}|n|^{2j}|g_{*,n}|^2\right)^{1/2}
 \le C j!\,r^{-j}.
```

Multiply by $`\epsilon^j/j!`$ and sum. By the triangle inequality the sum on the left controls the norm with weight $`e^{\epsilon |n|}`$. The sum on the right is $`C/(1-\epsilon/r)`$. So the angular parameter can move a little in the imaginary direction even at the inner end. This small gain gives exactly the real analyticity required by the problem.

[↗ Background 13 · Conformal maps](background.en.md#lesson-13)

<a name="folio-38"></a>

## 13.2　What did control theory ask first?

Imagine three arrows $`x_1,x_2,x_3`$ hidden under a desk. One meter displays the sum of the last two. Each press of a button leaves the first arrow alone, gives the second a half turn and the third a quarter turn. **Can repeated readings recover all three initial arrows?**

In control theory this is a question of [observability](https://ocw.mit.edu/courses/6-241j-dynamic-systems-and-control-spring-2011/2f03f88e1a714f3ccdb0b7b3f05a2c55_MIT6_241JS11_chap24.pdf). Write the arrows as complex numbers, the update as a matrix $`M`$ and the meter as $`C`$. Two initial states give the same readings precisely when their difference $`x`$ gives zero every time. This converts a question of distinguishing states into one of finding whatever can stay invisible.

```math
M=\mathrm{diag}(1,-1,i),\qquad Cx=x_2+x_3.
```

Try the test yourself. A first reading of zero tells us only that $`x_3=-x_2`$, so $`(a,b,-b)`$ is still possible. A second zero means

```math
CMx=-b-ib=0,\qquad x=(a,0,0).
```

How about the third reading? Since $`M(a,0,0)=(a,0,0)`$, another million readings make no difference. The dimension still hidden drops from two to one and then stays at one. Accurate readings alone provide no reason for a further drop.

We can run a related thought experiment with two scatterers. Illuminate them with the same input and record the difference of the two far fields. The difference depends linearly on the input and can play the role of $`C`$. Multiplication by an angular factor can play the role of $`M`$. The next section checks a case where this test leaves exactly one dimension invisible.

**What is allowed?** Our scattering problem supplies a single incident wave. The button here represents a mathematical operation for studying the difference operator. The experimenter cannot press it to add a new measurement to the data. What we gained control over was the arrangement of obstacles.

[↗ Background 22 · Observability](background.en.md#lesson-22)

<a name="folio-39"></a>

## 13.3　What changes as a beam becomes narrower?

Can we represent one plane wave along the first axis by a density equal to 1 in exactly that direction and zero elsewhere? Its integral with respect to $`dm=d\theta/(2\pi)`$ is zero. A single point has no arc length. Integrating this density produces the zero field at every observation point.

Try a small arc $`I_\delta`$ centred on that direction, with $`m(I_\delta)=\delta`$. Give it amplitude density $`1/\delta`$ and put zero outside. Its total weight is 1. There are two senses in which we might ask about closeness.

```math
f_\delta=\delta^{-1}\mathbf1_{I_\delta},\qquad
 \int f_\delta\,dm=1,\qquad
 \|f_\delta\|_{L^2(dm)}=\delta^{-1/2}.
```

**First watch the field in a room.** Superpose the plane waves with density $`f_\delta`$. From $`|e^{iu}-e^{iv}|\le|u-v|`$, for any fixed radius $`A_0`$ at wavenumber one we have

```math
\sup_{|X|\le A_0}\left|
 \int f_\delta(\theta)e^{ie(\theta)\cdot X}\,dm-e^{iX_1}\right|
 \le \pi A_0\delta .
```

Over a fixed room, narrowing the beam works. **Now look at the input.** As the fraction of the circle drops from one hundredth to one ten-thousandth, the root mean square rises from 10 to 100. The densities are unbounded in this norm. Average any continuous test function $`\chi`$ against the narrowing weights. The limit is $`\chi(0)`$. This evaluation operation is the directional point mass $`\delta_{e_x}`$.

Consequently, proving that every nonzero square-integrable angular density separates two objects would still leave the single prescribed plane wave untreated. The output difference might be nonzero on every narrow arc yet tend to zero. To exclude this would require a further lower bound.

[↗ Background 21 · Point masses](background.en.md#lesson-21)

<a name="folio-40"></a>

## 14　What did harmonic analysis and control contribute?

Multiplying by an angular phase had two very different effects.

**Filtering a fixed input.** Represent the incident wave by a measure $`\mu`$ on directions. One plane wave is a point mass $`\delta_d`$. Multiplication by the angular phase gives

```math
e^{i\theta}\delta_d=e^{i\theta_d}\delta_d .
```

If that wave already produces equal far fields for two objects, further multiplications only rescale it. A filtering procedure might reduce the input space one dimension at a time and still leave this last line fixed. Ruling out the last line would require a new argument.

In the specific construction of [Section 3 of the supplement](supplement.en.md), the shell eigenspace is exactly two-dimensional. Write $`\mathcal R`$ for the far-field difference and $`dm`$ for angular probability measure. The supplement proves

```math
\ker\mathcal R=\mathrm{span}_{\mathbb C}
 \{\delta_{e_x},\,\delta_{-e_x}+\psi\,dm\},
 \qquad \psi\ne0 .
```

Require that multiplication by $`e^{i\theta}`$ also gives a vector in the kernel. Comparing the two atoms forces the coefficient $`c`$ of the second generator to satisfy $`c(e^{i\theta}+1)\psi=0`$ almost everywhere. The dimension drops from two to one and stays there. Yet the kernel contains no nonzero $`L^2`$ density. This refinement is independent of the main proof.

**Placing physical objects.** The cosine $`\cos(\theta_j-\phi_j)`$ acts at different positions, each receiving a different phase. Spatial modulation produces our desired mode. Operator norms then control the return trip. These are the two calculations behind the control idea.

Harmonic analysis also works in two directions. At the walls, recovering small Fourier coefficients costs an exponential factor. At the disks, the unwanted phases must cancel before we take absolute values. Smallness can signal a dangerous inverse in Section 4 and an opportunity in Section 9.

[↗ Background 17 · Modulation](background.en.md#lesson-17)

<a name="folio-41"></a>

## 14.1　Why does the other invisible input involve a full circle?

Here is a tempting guess about the two-dimensional space above. If $`U`$ vanishes on both walls, so does its conjugate. Conjugating $`e^{iX_1}`$ gives $`e^{-iX_1}`$. Should illumination from the opposite direction alone also give a collision?

Consider the remaining term. An outgoing wave looks like $`e^{ir}/\sqrt r`$ at infinity. Its conjugate looks like $`e^{-ir}/\sqrt r`$. To keep the scattered term outgoing, we must account for the incoming part on the incident side.

Let $`\Gamma`$ denote the entire boundary of the smaller obstacle and $`q`$ its outward normal derivative of the total field. Use $`G=iH_0^{(1)}/4`$. With the signs of Section 6.4 the scattered term is $`-\int_\Gamma Gq`$. Conjugate and add and subtract the same outgoing potential. Suppressing the distance argument,

```math
\overline U=e^{-iX_1}
  -\int_\Gamma G\,\bar q\,ds
  +\int_\Gamma(G-\bar G)\bar q\,ds .
```

Since $`H_0^{(1)}=J_0+iY_0`$, we have $`G-\bar G=iJ_0/2`$. The angular average of Section 8 without the factor $`e^{i\theta}`$ gives $`J_0`$. The last term is therefore

```math
\int e^{i\omega\cdot X}\psi(\omega)\,dm(\omega),\qquad
 \psi(\omega)=\frac i2\int_\Gamma e^{-i\omega\cdot Y}
                      \overline{q(Y)}\,ds_Y .
```

The continuous part cannot be dropped. If it vanished, the conjugate of the original scattered wave would be both incoming and outgoing and hence zero. A unit plane wave would then have to vanish on the object by itself.

This produces two independent inputs. For the upper bound, the supplement also proves that the shell eigenspace has dimension exactly two and restriction of invisible inputs to the corresponding shell fields is injective. The conjugation argument alone gives a lower bound.

[↗ Background 18 · Holography](background.en.md#lesson-18)

<a name="folio-42"></a>

## 14.2　Which ideas suggested the design and which steps prove it?

A signal-processing student may find the expansion of $`h_j e^{i\phi_j}`$ into three terms the most useful equation here. A PDE student might immediately ask how we get from a small residual to exact zero at every point. They have put their fingers on different difficulties.

**Harmonic analysis gives three decompositions.** At the inner wall we decompose shape ripples. The winding reference phase sends the two frequencies of one real ripple through channels of different strength. At the array we decompose directional weights to retain the first angular harmonic. Between disks we decompose vectors indexed by disk number to estimate worst-case interactions. All three use $`e^{in\theta}`$. The first angle runs along a wall, the second points to a disk centre, and the third takes only finitely many values.

**One multiplication from communication theory matters here.** Brightness gives a positive real number while the desired field has complex phase. Keep a cross term from an interference measurement and illuminate it again with the same reference wave to reconstruct a copy of the required phase. [Sections 7.2 and 8.4 of the school reader](school.en.md) reach this multiplication through radio and holography. The logarithmic response of a disk then converts a real weight into a physical radius.

**Control theory changes the question.** We first asked whether an input could remain invisible. Then we used the common objects as design variables. In Section 12 the gain around a loop becomes a norm bound. Testing visibility and proving solvability in feedback are different calculations.

**Two steps turn approximation into equality.** The implicit function theorem and flux select walls locally. The contraction theorem makes the actual background agree with the one used to select them. A proof cannot tell us which inspiration was historically indispensable. The [research record](history.en.md) traces the turns supported by surviving documents.

[↗ Background 22 · Observability](background.en.md#lesson-22)

<a name="folio-43"></a>

## 15　Four questions to ask of the proof

**Hidden sources?** In Section 13 every disk density solves a genuine boundary equation. Keeping those densities after removing the disks would introduce active sources. All disks stay in place.

**An infinite device?** The estimates select a finite $`N`$ with strict slack. Shape iteration takes its limit after $`N`$ is fixed.

**A simply connected example?** Both obstacles have several components and a connected exterior. Each prescribed $`k,d`$ gets its own pair. The same pair need not work for other inputs.

**What did the machine check?** The [Lean guide](lean.en.md) traces the obstacles, unit amplitude, radiation condition and equality in every direction to the main formal refutation. The supplement, numerical exercises and [research history](history.en.md) have separate evidence.

[↗ Background 24 · Quantifiers](background.en.md#lesson-24)
