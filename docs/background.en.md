# A chalk line, a wave and a counterexample

[中文](background.zh.md) · [PDF](background.en.pdf) · [TeX](tex/background.en.tex) · [Index / 目录](README.md) · [Lab · download and open](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/lab.html) · [Worked examples](../tools/worked_examples.py)

Read in sequence or start with a question. Numbers at the end of each lesson are pages in the individual readers. Select one to return to the passage that uses it. If the calculus is unfamiliar, try the experiment first.

**Objects and measurements**　[01 Boundaries](#lesson-01) · [02 Phase](#lesson-02) · [03 Far fields](#lesson-03) · [04 Matching](#lesson-04)

**Waves on circles**　[05 Fourier modes](#lesson-05) · [06 Eigenvalues](#lesson-06) · [07 Bessel waves](#lesson-07) · [08 Layers](#lesson-08)

**Stability**　[09 Moving points](#lesson-09) · [10 Two controls](#lesson-10) · [11 Covariance](#lesson-11) · [12 Norms](#lesson-12)

**Shapes and flux**　[13 Conformal maps](#lesson-13) · [14 Strip width](#lesson-14) · [15 Implicit maps](#lesson-15) · [16 Flux](#lesson-16)

**Arrays and signals**　[17 Modulation](#lesson-17) · [18 Holography](#lesson-18) · [19 Logarithms](#lesson-19) · [20 Cancellation](#lesson-20)

**Inputs and proof**　[21 Point masses](#lesson-21) · [22 Observability](#lesson-22) · [23 Feedback](#lesson-23) · [24 Quantifiers](#lesson-24)

<a name="lesson-01"></a>

## 01　Does the chalk line belong to the object?

Draw a loop on paper and shade its inside. Keep track of three things. The shaded open region is $`H`$. The path of the pencil is the boundary $`\partial H`$. Together they make the closure $`\overline H`$. Where do we solve the wave equation? Erase the entire closure and keep the rest of the paper. To measure the value at the rim, approach it from outside.

Squeeze the circle into an ellipse or a kidney shape. As long as you go round once, end where you started and never visit a point twice on the way, you have a **Jordan curve**. The bounded region it encloses is a Jordan domain. A regular parametrization lets the pencil move with nonzero speed everywhere. Real analyticity requires each coordinate to agree locally with a convergent power series. The ellipse $`(2\cos t,\sin t)`$ qualifies. Its velocity $`(-2\sin t,\cos t)`$ can never have both entries zero.

Draw a small disk $`B`$ nearby, leaving a finger's width of white space. The two patches of color are separate. An ant can still walk between any two points of white paper. **The obstacle has two components and its exterior has one.** Shade a complete thick ring instead and the ant in the middle is trapped. Such a ring cannot serve as a single component here.

Enlarge the first object from $`H`$ to $`O`$, swallowing the outline of $`H`$ and staying clear of $`B`$. We have

```math
D_-=B\cup H,\quad D_+=B\cup O,\quad
 D_-\subsetneq D_+,\quad \overline{D_-}\subsetneq\overline{D_+}.
```

**Try one more inclusion.** Can we write $`\overline{D_-}\subset D_+`$? Put your pencil on the rim of $`B`$. This point belongs to the set on the left and lies outside the open set on the right. This small distinction explains why the theorem singles out the central part in its strongest nesting claim.

Turn to §1 of the high-school reader to see why a wall can be moved in this drawing.

**Try another drawing.** Center three open unit disks at $`(0,0),(2,0),(5,0)`$. The colored patches are disjoint. Do they qualify? The first two closures both contain $`(1,0)`$. Move the middle center to $`(2.1,0)`$. The gaps are now 0.1 and 0.9, which works. The problem sets no common minimum corridor width across all configurations.

**Where this helps**　School [5](school.en.md#folio-05) · Guide [1](proof.en.md#folio-01) [3](proof.en.md#folio-03)

<a name="lesson-02"></a>

## 02　How can one arrow store a whole tone?

Draw two axes on a table. Record the coordinates of an arrow as $`A,B`$. Pack them into $`U=A+iB`$. The curious rule $`i^2=-1`$ becomes familiar as soon as you draw it. Rotate $`(3,4)`$ a quarter turn counterclockwise to get $`(-4,3)`$. On paper $`i(3+4i)=-4+3i`$. A second quarter turn reverses the arrow.

Take that arrow of length five. Spin it clockwise at a steady rate and watch its shadow on the horizontal axis. Starting from $`(3,4)`$, the shadow after a turn through angle $`t`$ is

```math
P(t)=3\cos t+4\sin t .
```

Why the plus sign? At the start, the four upward units tip to the right as you turn clockwise. At $`t=0,\pi/2,\pi,3\pi/2`$ the readings are $`3,4,-3,-4`$. To measure time in seconds, use $`\omega t`$ for the angle. At $`f`$ revolutions per second, the angular speed is $`\omega=2\pi f`$.

**Phase** tells you where in the cycle you are. Length five tells you how far the shadow can reach. Another arrow, $`4+3i`$, has length five too, but its first reading is already different. Two amplitude plots can agree even when a receiver can distinguish the waves.

Try an addition that often goes wrong. Two speakers at one frequency separately produce $`3+4i`$ and $`-3+4i`$. What amplitude do they give together? Add coordinates first to get $`8i`$, then measure length to get 8. Adding the two lengths would give 10. That difference is an example of **interference**. On a nodal wall the incident and scattered arrows point exactly opposite ways and have equal length.

The addition here uses a common frequency. If the speeds differ, the angle between the arrows changes and one static diagram no longer suffices. In §1.2 of the high-school reader, try to keep two arrows cancelling after a quarter of a cycle.

**A measuring trick.** Suppose your meter only gives the peak amplitude. Can you retrieve both coordinates? Add a known reference arrow and square the new length. Try $`(1,0)`$ and $`(0,1)`$ separately.

```math
|U+1|^2-|U|^2-1=2A,\qquad |U+i|^2-|U|^2-1=2B .
```

The example gives squared readings $`25,32,34`$, recovering 3 and 4. You just tried a reference-based interference measurement. The original question supplies both coordinates directly. The construction uses neither of these extra reference beams.

**Where this helps**　School [2](school.en.md#folio-02) [3](school.en.md#folio-03) [4](school.en.md#folio-04) [7](school.en.md#folio-07) · College [2](college.en.md#folio-02)

<a name="lesson-03"></a>

## 03　Every echo fades in the distance. What can we compare?

Imagine a ripple spreading over a pond. At twice the radius the circle has twice the circumference. For a steady outgoing wave carrying roughly the same energy per second across each large circle, each meter gets half the power on average. Intensity scales like amplitude squared. That leaves about $`1/\sqrt2`$ times the amplitude. The pond helps us count circumference. The paper uses the far-distance law for planar acoustics.

At radius $`r`$, allow for spreading and for the rotation $`kr`$ due to the distance traveled, where $`k=2\pi/\text{wavelength}`$. First subtract the known incident field to get the echo $`s`$. With the receiver in direction $`\omega`$, undo the two effects in turn.

```math
s(r\omega)\quad\longmapsto\quad
\sqrt r\,s(r\omega)\quad\longmapsto\quad
\sqrt r\,e^{-ikr}s(r\omega).
```

The first step restores length. The second reverses the known rotation. Here $`e^{iu}=\cos u+i\sin u`$, so multiplication rotates an arrow by $`u`$. The limiting complex number as $`r`$ grows is the paper's $`F(\omega)`$.

Take $`k=1`$ and the toy signal $`s(r\omega)=2i e^{ir}/\sqrt r`$. At radius 100 its length is 0.2. At 400 it is 0.1. After the correction both give $`2i`$. Replace $`2i`$ by $`-2i`$. The amplitude table is unchanged, but the complex far field tells the signals apart immediately.

Why can't we add a circular wave coming in from far away? For $`e^{-ikr}/\sqrt r`$ the same correction leaves $`e^{-2ikr}`$, still turning. The problem requires the scattered wave to travel outward. This is the **Sommerfeld radiation condition**. In §1.2 of the undergraduate reader a derivative tests the direction directly.

Watch the letter $`\omega`$. On the last page it was an angular speed. In $`r\omega`$ it is a unit direction vector. The units often tell you which meaning to use.

**Can moving the receiver give you another illumination?** Draw a table with a row for each incident direction and a column for each receiver direction. Reading across the whole row still gives you only one row. Agreement there makes no immediate claim about the next one. Even if a symmetry lets you copy the row into a corresponding column, most of the table is still blank. The question supplies the prescribed row alone.

**Where this helps**　School [1](school.en.md#folio-01) [22](school.en.md#folio-22) · College [3](college.en.md#folio-03) [5](college.en.md#folio-05) [10](college.en.md#folio-10) · Guide [17](proof.en.md#folio-17)

<a name="lesson-04"></a>

## 04　If we know the value on a wall, why ask for the slope?

Stand a book on a table. Slide your finger along the spine and you move along a boundary. Lift it straight away from the cover and you measure distance from a wall. On a curve these directions are called tangential and normal. The paper uses $`\nu`$ for the unit normal from the object into the air.

Put the wall at $`x=0`$. Try the profiles $`\sin x`$ and $`2\sin x`$. Both give zero at the wall. At distance 0.01 their values are about 0.01 and 0.02. Divide each change by 0.01 to get roughly 1 and 2. The limits as the distance shrinks are the normal derivatives.

Now splice the first profile on the left to the second on the right. The result is continuous at the seam. Each side solves $`u''+u=0`$. Does the entire line solve it? If so, integrating from $`-h`$ to $`h`$ and using the fundamental theorem of calculus would give

```math
u'(h)-u'(-h)=-\int_{-h}^{h}u(x)\,dx .
```

The area on the right shrinks to zero. The left side tends to $`2-1=1`$. The splice has introduced a concentrated force. Along a curve a similar splice could introduce an extra layer of sources.

**Why is it safe to change walls?** In the small-obstacle experiment a single smooth field already runs from the inner boundary all the way out. If it vanishes again on an outer loop, simply discard everything inside that loop for the large obstacle. The surviving field has no new seam.

Here is a quick test of a proposed proof. Someone draws another circle and finds a standing wave vanishing on both rims of the shell. Which table is still missing? Compare the two slopes all around the outer circle, using the same normal on both sides. This is where §1.1 of the proof guide starts.

**A sign trap.** On the interval $`(a,b)`$ the outward normal points right at the right endpoint and left at the left endpoint. The derivative of $`u(x)=x`$ is 1 everywhere, yet its two outward normal derivatives are $`+1,-1`$. On a ring the outer normal is radial outward at the large circle and radial inward at the small circle. Treat the inner disk as a solid object and its own outward normal reverses again. Draw both arrows before reading a difference of boundary terms.

**Where this helps**　School [6](school.en.md#folio-06) · College [1](college.en.md#folio-01) [6](college.en.md#folio-06) [43](college.en.md#folio-43) · Guide [6](proof.en.md#folio-06)

<a name="lesson-05"></a>

## 05　Why turn backward to identify a ripple?

Put four markers at east, north, west and south. Walk around the circle and record four arrows $`3,i,1,-i`$. A friend suspects that the data hide a wave making one positive turn per lap. How could you extract it?

Draw the wave you seek. If its length is one and it starts on the right, it reads $`1,i,-1,-i`$ at the markers. To line up those arrows, **undo the angle already traveled** at every position. Complex conjugation reverses the vertical coordinate. For a unit arrow $`e^{i\theta}`$ that gives $`e^{-i\theta}`$.

| Position | East | North | West | South |
|---|---|---|---|---|
| Reading | $`3`$ | $`i`$ | $`1`$ | $`-i`$ |
| Multiply by | $`1`$ | $`-i`$ | $`-1`$ | $`i`$ |
| Product | $`3`$ | $`1`$ | $`-1`$ | $`1`$ |

The average is 1. Subtract the corresponding $`1,i,-1,-i`$ from the original readings. The remainder is $`2,0,2,0`$. This is the constant 1 plus $`1,-1,1,-1`$, a wave making two turns.

Make the markers denser. In the limit the average is an integral. To find the part making $`n`$ turns, undo $`n\theta`$.

```math
f_n=\frac1{2\pi}\int_0^{2\pi}f(\theta)e^{-in\theta}\,d\theta .
```

This is a **Fourier coefficient**. Feed it a different wave $`e^{im\theta}`$. The product makes $`m-n`$ turns. If $`m\ne n`$ the average over those complete turns is zero. This is orthogonality.

Do four points guarantee that only those three waves were present? Try a wave making five turns. At our four markers it takes exactly the same steps as the one-turn wave. We found one possible decomposition. Try the same trap with eight real measurements in §3.1 of the high-school reader.

**Try another reading.** Sample halfway between east and north. One turn predicts $`(1+i)/\sqrt2`$, five turns predict $`-(1+i)/\sqrt2`$. Why opposite? At an eighth of a lap the four extra turns amount to a half turn. Keep the other two waves and replace just the one-turn wave with the five-turn wave. How much does this prediction change?

Subtract the common terms and compare the two remaining unit arrows. The difference has length 2. The two tables that agreed at four points suddenly differ by two whole units at the fifth.

**Where this helps**　School [12](school.en.md#folio-12) [14](school.en.md#folio-14) [23](school.en.md#folio-23) [30](school.en.md#folio-30) · College [4](college.en.md#folio-04) [11](college.en.md#folio-11) [16](college.en.md#folio-16) [39](college.en.md#folio-39) · Guide [8](proof.en.md#folio-08)

<a name="lesson-06"></a>

## 06　Why does a drum favor certain pitches?

Draw a string of length $`\pi`$ with fixed ends. Try the spatial profile $`u(x)=\sin(kx)`$. The left end is always zero. The right end requires $`\sin(k\pi)=0`$. For $`k>0`$ only positive integers survive. At $`k=1`$ the whole string forms one hump. At 2 a node appears in the middle. At $`3/2`$ the right end would sit at $`-1`$, breaking the rule.

Twice differentiating gives $`-u''=k^2u`$. A number $`k^2`$ allowing a nonzero profile to satisfy both the equation and the endpoint conditions is an **eigenvalue**. The profile is an eigenfunction. Prescribing the function's value at a boundary gives a Dirichlet condition. Here that value is zero. If we allowed the zero function, every pitch would pass by staying silent.

Replace the string by a circular membrane. We add curvatures along two axes to obtain $`-\Delta u=k^2u`$. At fixed radius try two different angular patterns.

```math
J_1(r)\cos\theta,\qquad J_1(r)\sin\theta .
```

For the moment treat $`J_1`$ as a radial profile to be found. If it vanishes at $`a,b`$, both patterns vanish at both rims of the ring. At east the second pattern vanishes while the first can have height. At north the roles reverse. Neither is a multiple of the other. They can share a pitch. That eigenvalue has at least two independent shapes.

**Make one arrow from the two shapes.** Use the first as its horizontal coordinate and the second as its vertical coordinate. Each pattern has an extra diameter of zeros. Does either diameter survive? Away from the center, sine and cosine never vanish together. Both zero circles survive. Our arrow is precisely $`J_1(r)e^{i\theta}`$.

In §0.3 of the proof guide, count the lower fundamental vibration too. That explains why the number 3 enters the argument.

**Change the question.** Does sharing a pitch let any wave fit those two circles? Try $`e^{ix}`$. Its length is 1 everywhere, so it has no zero at all. An eigenvalue tells us which local vibrations the region can support. Exciting a suitable one with the actual illumination requires the matching condition from page 4. The construction has to address both tasks.

**Where this helps**　School [8](school.en.md#folio-08) [9](school.en.md#folio-09) · College [7](college.en.md#folio-07) · Guide [2](proof.en.md#folio-02) [4](proof.en.md#folio-04) [5](proof.en.md#folio-05) [18](proof.en.md#folio-18)

<a name="lesson-07"></a>

## 07　Where did a Bessel function come from?

Imagine water flowing radially across a circle. As the radius grows from $`r`$ to $`r+h`$, the same angle cuts out a longer outer arc. Equal flow per meter would send more water across the outer arc. Second derivatives in polar coordinates have to account for that spreading.

For a radial function $`f`$, picture $`f'(r)`$ as the flow per meter. Subtract inflow from outflow, divide by the area of the thin ring, and take a limit.

```math
\lim_{h\to0}\frac{2\pi(r+h)f'(r+h)-2\pi r f'(r)}
 {\pi((r+h)^2-r^2)}
 =f''(r)+\frac1r f'(r).
```

Now allow ripples along the circle. A short arc has length $`r\,d\theta`$, giving a factor of $`1/r^2`$ for two derivatives along the arc. The second angular derivative of $`e^{in\theta}`$ is $`-n^2e^{in\theta}`$. Substitute into the wave equation at wavenumber 1 and cancel the shared angular factor.

```math
f''+\frac{f'}r+\left(1-\frac{n^2}{r^2}\right)f=0 .
```

This is Bessel's equation. Take $`n=1`$ and try $`f=Ar+Br^3+\cdots`$. Multiply by $`r^2`$. At degree one we get $`A-A=0`$. At degree three we get $`6B+3B-B+A=0`$, so $`B=-A/8`$. Normalize the initial slope to $`A=1/2`$. We obtain $`r/2-r^3/16+\cdots`$. At $`r=2`$ those first two terms give $`1-1/2`$.

This is where the calculation in §2.2 of the high-school reader begins. If we can put a receiver at the center, we need a regular solution. Once the disk removes the center, a second independent solution can help build an outgoing circular wave. Continue in §2.2 of the undergraduate reader.

**Find the third term.** Add $`Cr^5`$ after $`Br^3`$. In the equation multiplied by $`r^2`$, degree five contributes $`20C+5C-C+B=0`$. Hence $`C=1/384`$. At $`r=2`$ we gain $`32/384=1/12`$. The running total becomes $`0.58333\ldots`$. You can now teach someone to derive three terms without a table of functions.

**Where this helps**　School [10](school.en.md#folio-10) [24](school.en.md#folio-24) · College [8](college.en.md#folio-08) [9](college.en.md#folio-09)

<a name="lesson-08"></a>

## 08　Why does adding echoes give a boundary integral?

Put eight equally spaced markers on the wall. Each short segment has length $`\Delta s`$. Suppose its equivalent source strength per meter is $`q(y_j)`$. Let $`G(X,y_j)`$ describe propagation from segment $`j`$ to receiver $`X`$. Compute one contribution, then add.

```math
\sum_j G(X,y_j)q(y_j)\Delta s
 \ \longrightarrow\ \int_\Gamma G(X,y)q(y)\,ds_y .
```

Double the number of segments. Each length must halve. Otherwise even $`Gq=1`$ everywhere would give a result twice as large. On a circle of radius $`\rho`$ we have $`ds=\rho\,d\theta`$. To use the angular average $`d\theta/(2\pi)`$, restore a factor of $`2\pi\rho`$. When two coefficients for one disk look different, first check whether this factor has moved into the density.

**Why can this represent the scattered wave?** Start with the product rule on a segment. Expanding the left side gives

```math
(G u'-u G')'=G u''-u G'' .
```

If both functions solve $`f''=-f`$, the right side cancels. Integrate and only the values and slopes at the two ends survive. In the plane, Green's identity replaces the endpoints by a whole boundary. Choose $`G`$ with a unit point source at the receiver and cut out a tiny circle there. Its contribution in the limit recovers $`u(X)`$.

Apply the formula first to the outgoing field outside and then to the regular incident field inside. Combine their boundary terms. The normal derivative of the kernel is multiplied by $`U=0`$, leaving the normal derivative $`q`$ of the total field. With the paper's normals and fundamental solution the result is $`s=-\int_\Gamma Gq\,ds`$. This is the layer in a **single-layer potential**. The boundary condition determines the density. Choosing it freely would change the experiment.

In §6.4 of the proof guide, track the inner sign and the way the two sets of boundary data combine.

**Check the units.** At radius 0.1 suppose the kernel times the density per meter is 3. The integral along the rim is $`3\times0.2\pi=0.6\pi`$. For an angular average the constant being averaged should now be $`0.6\pi`$. Using 3 would lose the length factor during the change of coordinates.

**Where this helps**　School [33](school.en.md#folio-33) · College [25](college.en.md#folio-25) [38](college.en.md#folio-38) · Guide [20](proof.en.md#folio-20) [30](proof.en.md#folio-30)

<a name="lesson-09"></a>

## 09　What changes when a curve moves?

Put a thermometer at mark 2 on a road. Initially the temperature is $`T_0(x)=x^2`$. Someone changes it to $`T_\epsilon(x)=x^2-3\epsilon`$. At the same time you move the thermometer to $`2+\epsilon`$. What do you read?

```math
T_\epsilon(2+\epsilon)=4+4\epsilon+\epsilon^2-3\epsilon
 =4+\epsilon+\epsilon^2 .
```

Keep the position fixed and the rate is $`-3`$. Keep the original temperature profile and move the instrument alone, and the first-order rate is 4. Do both and you get $`4-3=1`$. That is the chain rule at a moving observation point.

Replace temperature by the total wave. Take a point $`Y`$ on the old boundary and move it by $`\epsilon h`$ along the unit normal. Call the new field $`U_\epsilon`$. We know the derivative along the moving point because the boundary value must stay zero.

```math
0=\left.\frac{d}{d\epsilon}U_\epsilon(Y+\epsilon h\nu)
 \right|_{\epsilon=0}
 =\dot U(Y)+h\,\partial_\nu U_0(Y).
```

Here $`\dot U`$ asks how the field changes at fixed spatial coordinates. Rigorously one may start in the air and take a trace at the boundary. An old point swallowed by the new object cannot serve as a physical receiver there. Rearranging the equation gives boundary data $`-h\,\partial_\nu U_0`$ for $`\dot U`$.

Now put the instrument on a second curve farther out. Initially that curve only measures the field. Moving it leaves the scattering by the first object alone. First move the inner wall and hear its effect propagate outward. Then move the measurement curve and record the local effect. One change travels through the air. The other reads the slope already there. This gives two real actions a chance to control a complex reading.

Back in §3.1 of the undergraduate reader, switch off the actions in turn. Which experiment still needs a propagation coefficient?

**Reverse one move.** Put the thermometer at $`2-\epsilon`$ while keeping the new profile $`x^2-3\epsilon`$. You get $`4-7\epsilon+\epsilon^2`$. The rate changes from 1 to $`-7`$. Only the contribution from moving the receiver reverses. Lumping both terms together could send the correction the wrong way.

**Where this helps**　School [13](school.en.md#folio-13) · College [12](college.en.md#folio-12) [14](college.en.md#folio-14) [15](college.en.md#folio-15) · Guide [10](proof.en.md#folio-10) [11](proof.en.md#folio-11)

<a name="lesson-10"></a>

## 10　How can you tell if two knobs do the same job?

Move a spot of light from $`(3,1)`$ to the origin. One click of knob A displaces it by $`(1,1)`$. Knob B gives $`(1,-1)`$. For $`x,y`$ clicks we need

```math
3+x+y=0,\qquad 1+x-y=0 .
```

Add to get $`x=-2`$. Subtract to get $`y=-1`$. If B instead gives $`(2,2)`$, every adjustment stays on the same diagonal. The difference of the coordinates starts at 2 and never changes. A determinant tests whether two arrows in the plane are parallel. First we got $`1(-1)-1(1)=-2`$. The second pair gives $`1(2)-1(2)=0`$.

**Is a nonzero determinant enough for comfort?** Change B to $`(1,1+\delta)`$. Subtraction gives $`\delta y=2`$. For $`\delta=0.001`$ you need two thousand clicks. Even a small initial error can require a large displacement.

In the paper every angular ripple has its own pair of arrows. Solving for the whole boundary resembles pushing infinitely many spots to the origin at once. First ask whether any pair is exactly parallel. Then ask whether the angle can get so small that the adjustments become unaffordable. These questions need separate answers.

Here is one more distinction. Write the spot as $`3+i`$. Both knob settings can be real and still correct the entire complex error. **Real linearity** means actions can be scaled by real numbers and added. Complex conjugation is real linear too. It sends $`i`$ to $`-i`$, so it cannot simply pass through a complex scalar.

In §3.2 of the undergraduate reader one equation is conjugated before it is subtracted from the other. Section 6 deals with the price of the adjustment.

**Stress test.** Take $`\delta=1/n`$ and start at $`(1/n,0)`$. The spot approaches the origin. Subtraction still gives $`\delta y=1/n`$, so $`y=1`$ and $`x=-1-1/n`$. The errors tend to zero while neither correction does. Solvability in every individual case leaves a stability question.

**Where this helps**　School [11](school.en.md#folio-11) [15](school.en.md#folio-15) · College [13](college.en.md#folio-13) [28](college.en.md#folio-28) · Guide [12](proof.en.md#folio-12)

<a name="lesson-11"></a>

## 11　Why does comparing two waves call for probability?

Mix two materials. Material A preserves 80 percent of a signal and B preserves 20 percent. Equal shares give an average of 50 percent. Now keep one part A and give B three parts.

```math
\frac{1\cdot0.8+3\cdot0.2}{1+3}=0.35 .
```

Why must the average drop? Extra weight went to the lower retention rate. Call the rate $`D`$ and the extra weight factor $`W`$. With the original equal shares, $`D`$ averages 0.5 and $`W`$ averages 2. Their product $`DW`$ averages only 0.7. The average of the product minus the product of the averages is $`0.7-0.5\times2=-0.3`$. That difference is called **covariance**.

Write $`E`$ for averaging with the old shares. The new average is $`E(DW)/E(W)`$. Subtract the old average. The difference above now appears on top.

```math
\frac{E(DW)}{E(W)}-E(D)
 =\frac{E(DW)-E(D)E(W)}{E(W)} .
```

The denominator is positive and the numerator negative. The drop is $`0.3/2=0.15`$. With a thousand materials, compare them in pairs. Whenever lower $`D`$ goes with greater $`W`$, the differences $`(D_i-D_j)(W_i-W_j)`$ multiply to something nonpositive. One strictly negative product with positive shares on both sides suffices for a strict drop.

Section 5.2 of the undergraduate reader replaces the material index by a continuous variable and the shares by positive weights inside an integral. There $`D`$ is a ratio of kernel values. Its average gives a squared amplitude ratio. The factor $`W`$ comes from increasing the angular order. Probability supplies a way to compare two weighted averages. The positions and sizes of the disks are still specified by formulas.

**Check the sign.** Form four ordered pairs. Equal materials give zero. For A followed by B the product of differences is $`(0.8-0.2)(1-3)=-1.2`$. Reversing them gives the same number. Weight each pair by one quarter and add to get $`-0.6`$. Divide by two for the two orders and recover $`-0.3`$. This explains the half in the double sum.

**Where this helps**　College [17](college.en.md#folio-17) · Guide [13](proof.en.md#folio-13)

<a name="lesson-12"></a>

## 12　How do you measure the length of an infinite list?

Imagine two combs, one with ten teeth and another with a thousand. The tips move up and down by 0.01. A ruler measuring peak displacement rates them equally. Run a finger across them and the shaking feels different. Write the error around a circle as $`h(\theta)=0.01\cos(n\theta)`$. The amplitude stays at 0.01. The largest slope is $`0.01n`$.

How can we combine errors without cancellation? Square, average and take a square root. For a complex function use the square of the absolute value.

```math
\|h\|_2=\left(\frac1{2\pi}\int_0^{2\pi}|h|^2\,d\theta\right)^{1/2}.
```

A rule for measuring length is called a norm. To include slope, add $`\|h\|_2^2`$ and $`\|h'\|_2^2`$ before taking the square root. For the comb we get $`0.01\sqrt{(1+n^2)/2}`$. This is about 0.071 for ten teeth and 7.07 for a thousand. We just computed a standard first-order Sobolev norm.

Why does $`(1+n^2)^s`$ turn up? Each angular derivative multiplies the term of order $`n`$ by $`in`$. Squaring its length introduces $`n^2`$. Charging more for high frequencies lets one norm keep track of several derivatives. Orthogonality from page 5 makes mixed terms from different frequencies disappear under averaging.

A **function space** here collects functions of finite length under a chosen rule. Completeness means approximations that become arbitrarily close to each other have a limit inside the space. A complete normed vector space is a Banach space. When we adjust the wall again and again, we need the limit to remain an allowed displacement.

Section 6.1 of the undergraduate reader adds another factor to compensate for what the high frequencies lose in transit.

**What does the new rule catch?** Take $`h_n=\sin(n\theta)/n`$. Its height is at most $`1/n`$, which tends to zero. Its slope is $`\cos(n\theta)`$, with peak 1 and mean square $`1/2`$ for every $`n`$. The sequence approaches zero under a height-only test and fails that test in the new norm. When the paper says close, ask which norm it means.

**Where this helps**　College [18](college.en.md#folio-18) [20](college.en.md#folio-20) [26](college.en.md#folio-26) · Guide [21](proof.en.md#folio-21) [31](proof.en.md#folio-31)

<a name="lesson-13"></a>

## 13　Can a curved grid keep its axes perpendicular?

Draw a tiny right angle on graph paper. Place its vertex at the complex number $`1+i`$, with sides pointing right and up. Send every point $`z`$ to $`z^2`$. Does the angle get crushed?

Take one step. A step $`h`$ to the right becomes $`2(1+i)h+h^2`$. A step $`ih`$ upward becomes $`2(1+i)ih-h^2`$. Cut the step by ten. The linear terms shrink by ten, the squared terms by a hundred. Close up, both sides have been multiplied by the same number $`2(1+i)`$. One still looks like a quarter turn of the other.

This is what **conformal** means here. A function complex differentiable at every point of a neighborhood is called holomorphic. Wherever its derivative is nonzero, its linear part rotates and scales uniformly. Watch the origin in our example. Opposite real numbers have the same square and the derivative vanishes at zero. Even a derivative that never vanishes would leave a separate global check for overlaps.

The paper starts with a more orderly picture. Write $`\xi=x+i\theta`$ and set

```math
P_0(\xi)=ae^\xi=ae^x(\cos\theta+i\sin\theta),\qquad
 L=\log(b/a).
```

Travel $`L`$ units to the right on the paper. The radius grows from $`a`$ to $`b`$. Travel that far again and the radius becomes $`b^2/a`$. A vertical step of $`2\pi`$ returns to the same point, so identify the top and bottom edges. **The walls sit at $`x=0,L`$. The grid continues to $`2L`$.** That extra strip of air adds no third obstacle.

Draw finer and finer ripples. How far must a change at the far right travel in grid coordinates to reach the outer wall? What about a change from the far left? Both travel $`L`$. Sections 6.2 and 7 of the undergraduate reader use those equal distances.

**Try to force an overlap.** Unroll the paper and use two copies in the vertical direction, allowing $`0<\theta<4\pi`$. Take $`x+i\pi`$ and $`x+3i\pi`$. They lie $`2\pi`$ apart on paper but both land at $`-ae^x`$. The derivative is nonzero at both. The proof takes points modulo one period and checks that the deformed grid remains one-to-one.

**Where this helps**　School [18](school.en.md#folio-18) · College [21](college.en.md#folio-21) [22](college.en.md#folio-22) · Guide [15](proof.en.md#folio-15) [19](proof.en.md#folio-19) [37](proof.en.md#folio-37)

<a name="lesson-14"></a>

## 14　What goes wrong if we simply magnify the fine print?

Project fine stripes onto a screen. Contrast at order $`n`$ is multiplied by $`e^{-nL}`$. To recover a pattern, multiply by $`e^{nL}`$. But the screen also has errors. Suppose the error at order 800 is only down to $`e^{-800(L-0.01)}`$. What survives the magnification?

```math
e^{800L} e^{-800(L-0.01)}=e^8\approx 2981 .
```

The difference of 0.01 concerns an exponential decay rate. At order 1600 the result is squared again. Each individual magnification is finite, yet the whole sequence can become unmanageable.

**Why does decay occur?** Try a model with an explicit solution. Let $`x`$ be distance from a straight line carrying the pattern and let $`\theta`$ range over one turn. Try $`f(x)\cos(n\theta)`$. Require the two second derivatives to add up to zero. Then $`f''=n^2 f`$. For $`n>0`$, the solution starting at 1 and staying bounded to the right is $`e^{-nx}`$. The finer the pattern, the faster we lose sight of it.

The actual wave equation has an extra term. Section 7.2 of the undergraduate reader treats it as contributions distributed through the grid. A source at $`y`$ has some accuracy to start with. To reach $`x`$ it travels another $`|x-y|`$. Write $`d(x)`$ for horizontal distance to the nearest end. A detour cannot beat the shortest route.

```math
d(x)\le |x-y|+d(y).
```

At $`x=L`$ equality holds for every intermediate point $`0\le y\le L`$ on the way from the left. This explains why the required exponential rate is just attainable and why the estimate gives no extra margin for free.

**Why call this a strip?** Allow a small imaginary part in the angle. Then $`e^{in(\theta+iy)}=e^{in\theta}e^{-ny}`$. Positive orders grow on one side and negative ones on the other. Working throughout $`-L<y<L`$ requires decay at both ends of the Fourier sequence. This width lives in a complex angle plane. Radio bandwidth uses temporal frequencies and different units.

**Where this helps**　School [16](school.en.md#folio-16) · College [19](college.en.md#folio-19) [23](college.en.md#folio-23) [24](college.en.md#folio-24) · Guide [14](proof.en.md#folio-14) [16](proof.en.md#folio-16)

<a name="lesson-15"></a>

## 15　Does finding the right knobs solve a nonlinear problem?

Suppose a meter reads $`F(x,v)=x+x^2-v`$. The setting $`x`$ is yours to choose. The environment supplies $`v`$. At zero for both, the meter is balanced. Now the environment changes slightly. First ask a small question. Holding $`v`$ fixed, does a small adjustment of $`x`$ near zero move the needle?

The derivative in $`x`$ at the origin is 1. This gives the direction for a first correction. Multiply the current reading by the inverse of that old derivative and subtract the result from the current setting.

```math
x_{\rm new}=x-F(x,v)=v-x^2.
```

If $`|v|\le0.05,\ |x|\le0.1`$, the new setting has magnitude at most 0.06, still inside the interval. Take a step from two positions $`x,y`$. The new separation is $`|x+y||x-y|`$, at most a fifth of the old one. Successive steps shrink by the same factor. The sum of all remaining step lengths is at most $`1/(1-0.2)=1.25`$ times the next step. A limit exists. Substitute it back and the meter reads exactly zero.

You just proved a case of the **contraction principle**. Regard the limit as a function $`x(v)`$ of the environment and you have constructed an implicit function. The implicit function theorem carries this idea to many variables, even an entire curve as a setting. The linear equation must have a stable inverse and nearby derivatives must stay close enough.

Why insist on a neighborhood? Try $`x^2-v`$ and start from the origin again. Positive $`v`$ gives two nearby solutions, negative $`v`$ none. The derivative at zero has failed.

Here we solve twice. Choose both walls for a prescribed local background. Then send the inner wall's echo back to the array and require the resulting background to match the assumed one. In §§8.2 and 12.1 of the undergraduate reader mark which unknown changes in each argument.

**Where does exactness enter?** Suppose two fixed points $`a,b`$ existed in the interval. Their distance after one step would equal $`|a-b|`$ and be at most a fifth of it. It must be zero. This proves local uniqueness. Stopping after ten steps still gives an approximation. The estimate on the whole sequence and the valid passage to its limit give an exact solution.

**Where this helps**　School [17](school.en.md#folio-17) [40](school.en.md#folio-40) · College [29](college.en.md#folio-29) · Guide [9](proof.en.md#folio-09) [23](proof.en.md#folio-23)

<a name="lesson-16"></a>

## 16　How can one balance sheet identify a single entry?

A room has four doors. Take exits as positive and entries as negative. The counts $`3,-2,4,-5`$ add to zero. Does that mean nobody passed through the doors? The answer changes if three doors are already shut and the last one allows only exits.

The same issue appears with waves. Write $`U=A+iB`$. Call the rates of change along a normal $`\partial_\nu A,\partial_\nu B`$. Compute

```math
j_\nu=\mathrm{Im}(\overline U\,\partial_\nu U)
 =A\,\partial_\nu B-B\,\partial_\nu A .
```

Under our time convention this is proportional to mean outward energy flow. Try $`U=e^{ix}`$ on a line. Its rightward $`j`$ is 1. A wave $`e^{-ix}`$ gives $`-1`$. A standing wave $`\cos x`$ gives zero even where the pressure is large.

Why do the books balance? Differentiate the currents along the two coordinate axes and add. Products of first derivatives cancel. What remains is $`A\Delta B-B\Delta A`$, zero because the two parts solve the same wave equation. The divergence theorem adds up all the small boxes. Each interior edge occurs twice with opposite signs, leaving only the boundary.

Now look at the two walls. At the inner one $`U=0`$, so it contributes nothing. Every other error on the outer wall has been removed. Only $`U=icJ_1'(b)e^{i\theta}`$ can remain, with **one real number** $`c`$ for the entire wall. At the reference circle the normal derivative is $`J_1'(b)e^{i\theta}`$. Substitution gives $`-cJ_1'(b)^2`$ per unit length and $`-2\pi bJ_1'(b)^2c`$ around the circle.

After deformation the coefficient multiplying $`c`$ remains close to that nonzero number. The total is zero, forcing $`c=0`$. Without the earlier elimination of other errors we would be back to the four doors. See §8.3 of the undergraduate reader.

**Check the minus sign.** Let $`Q=J_1'(b)e^{i\theta}`$. At one point insert $`icQ`$ for the error and use $`Q`$ for the reference normal derivative. Then $`\overline{icQ}\,Q=-ic|Q|^2`$. Conjugation gives the sign. On the deformed wall the derivative changes too, so factor $`c`$ out of the integral before using continuity to check the remaining sign.

**Where this helps**　School [19](school.en.md#folio-19) [20](school.en.md#folio-20) · College [27](college.en.md#folio-27) [30](college.en.md#folio-30) · Guide [22](proof.en.md#folio-22)

<a name="lesson-17"></a>

## 17　How does a radio recover a slow tone?

Put two clocks on a desk. One hand makes 100 turns a second and another 98. How fast does the angle between the hands turn? The difference, two turns a second, changes slowly. That difference lets us recover a slow message carried by something very fast.

Measure $`t`$ in seconds and write $`c_j(t)=\cos(2\pi jt)`$. To put a two-cycle message onto the fast wave, try $`c_2 c_{100}`$. Add the cosine formulas for a sum and a difference, then divide by two.

```math
c_2c_{100}=\tfrac12 c_{98}+\tfrac12 c_{102}.
```

Where did the 2 go? The receiver multiplies again by a synchronized copy of $`c_{100}`$. The 98 term produces 2 and 198. The 102 term produces 2 and 202. The two copies at 2 add up.

```math
c_2c_{100}^2=\tfrac12 c_2+\tfrac14 c_{198}+\tfrac14 c_{202}.
```

An ideal filter passing only frequencies below 10 hertz recovers half the message. If the receiver uses a reference a quarter of a period out of step, the low-frequency message disappears. The reference phase matters.

**Back to the disks.** A disk sits at angle $`\theta`$. The incident wave has turned by $`\phi=R\cos\theta`$ when it reaches the disk. The desired sum needs $`e^{i\theta}`$. Put the difference of the angles into the positive length $`2+\cos(\theta-\phi)`$. Multiplication gives

```math
(2+\cos(\theta-\phi))e^{i\phi}
 =2e^{i\phi}+\tfrac12 e^{i\theta}+\tfrac12 e^{i(2\phi-\theta)} .
```

The middle term has exactly the phase we wanted. Two other terms remain. The disk array has no radio to filter them out. Waves from different locations must do the work when added, and the proof has to show that enough cancellation occurs. In §8 of the high-school reader see how sampling at the wrong positions can ruin cancellation.

**Place a disk on the right.** Set $`\theta=0,\phi=\pi`$. The length is $`2+\cos(-\pi)=1`$, so multiplying by the incident arrow must give $`-1`$. On the right the three terms are $`-2,1/2,1/2`$. They do give $`-1`$. The desired term even points the opposite way from this disk's total. We need the sum over the array.

**Where this helps**　School [25](school.en.md#folio-25) [26](school.en.md#folio-26) [27](school.en.md#folio-27) · College [31](college.en.md#folio-31) [33](college.en.md#folio-33) · Guide [25](proof.en.md#folio-25) [32](proof.en.md#folio-32) [40](proof.en.md#folio-40)

<a name="lesson-18"></a>

## 18　How can a photograph store a direction?

Represent light by an arrow with two coordinates too. At a point receiving $`U=A+iB`$, an ideal photographic plate records a quantity proportional to $`A^2+B^2`$. For the four arrows $`1,i,-1,-i`$ it records 1 every time.

Let a known reference beam reach the point too. Give it the arrow 1. Apply the arithmetic of page 2.

| Original | $`1`$ | $`i`$ | $`-1`$ | $`-i`$ |
|---|---|---|---|---|
| With reference | $`2`$ | $`1+i`$ | $`0`$ | $`1-i`$ |
| Brightness | 4 | 2 | 0 | 2 |

Pause here. Up and down remain indistinguishable. **One reference at one isolated point cannot recover an arbitrary phase.** We could measure again with another reference. Another idea from holography gives the reference a regular phase change across positions, producing fringes that can separate contributions in space. See §8.4 of the high-school reader for the source of the analogy.

In a one-dimensional model the reference at $`x`$ is $`e^{iKx}`$. Expand the recorded real brightness.

```math
|U+e^{iKx}|^2=|U|^2+1+Ue^{-iKx}+\overline U e^{iKx}.
```

Multiply the record by that same reference wave. The last two terms become $`U+\overline U e^{2iKx}`$. If $`U`$ varies slowly and $`K`$ is large, the other copy carries fine fringes. Recognize the doubled angle from the previous page?

Both examples put a complex target into a real record and recover it with a known rotation. A photograph can have zero brightness. Every disk needs a positive radius. Lifting the cosine by 2 makes it possible to put a disk at every position. The proof must also control how the disks illuminate each other.

**Where does the analogy fail?** Put $`U=e^{iKx}`$. Both waves stay in step. Brightness is 4 everywhere. Multiply by the reference and all terms turn together, so fringe spacing cannot separate them. An analogy suggests the formula. The next step is to prove actual phase separation for the problem at hand.

**Where this helps**　School [28](school.en.md#folio-28) [32](school.en.md#folio-32) · Guide [41](proof.en.md#folio-41)

<a name="lesson-19"></a>

## 19　Why does a tiny disk need an exponential radius?

Try a simpler steady heat-flow problem. Hold a small circle of radius $`\rho`$ at temperature 1 and the outer circle of radius 1 at temperature 0. There are no sources between them and temperature depends only on radius. The same heat per second crosses every circle. Circumference grows with $`r`$, so flow per meter scales as $`1/r`$. Page 7 gives the same equation $`(rT')'=0`$.

Integrate once to get $`T'=C/r`$ and again to get $`T=C\log r+D`$. The outer condition gives $`D=0`$, the inner one $`C=1/\log\rho`$. Taking the conductivity to be 1, the total outward flow is

```math
-2\pi rT'(r)=\frac{2\pi}{\log(1/\rho)} .
```

Shrink the radius from $`10^{-3}`$ to $`10^{-6}`$. The radius falls by a factor of a thousand and the flow only halves. Prescribe flow $`Q`$ first and we must set $`\rho=\exp(-2\pi/Q)`$. Going from size to response gives a logarithm. Reversing the question gives an exponential.

**Does sound have the same constant?** A sound wave has a wavenumber and must radiate outward. Heat flow explains the logarithm. The acoustic coefficient needs a new calculation on the small circle. For unit incident value at the center, write $`H_0^{(1)}`$ for the standard outgoing circular wave. The mean boundary equation is

```math
J_0(\rho)+b_0 H_0^{(1)}(\rho)=0 .
```

At small radii $`J_0`$ tends to 1 and $`H_0^{(1)}`$ has leading term $`(2i/\pi)\log\rho`$. Then $`|b_0|`$ is about $`\pi/(2\log(1/\rho))`$. The constant in the exponent has changed. Insert the target strength $`M\sqrt R\,h_j/N`$ and the radius in §9.3 of the high-school reader becomes much easier to predict.

The real disk must satisfy the condition all around the circle. This page has only examined the average.

**Try the compass.** Use just the leading term. To raise $`|b_0|`$ from 0.05 to 0.1, change the radius from $`e^{-10\pi}`$ to $`e^{-5\pi}`$. Doubling the response multiplies the radius by $`e^{5\pi}`$, about 6.64 million. The high-school reader puts the radii back into the full circular-wave formula to measure the discrepancy.

**Where this helps**　School [34](school.en.md#folio-34) [35](school.en.md#folio-35) [36](school.en.md#folio-36) · College [36](college.en.md#folio-36) · Guide [24](proof.en.md#folio-24) [26](proof.en.md#folio-26)

<a name="lesson-20"></a>

## 20　How large can ten thousand small contributions get?

Start with five unit arrows. Point them all right and the sum has length 5. Turn by $`72^\circ`$ each time and the arrows close into a regular pentagon. Their sum is zero. Change each turn slightly. How large is the gap?

Write the turn as $`\delta`$ and the total as $`S=1+e^{i\delta}+\cdots+e^{i(N-1)\delta}`$. Rotate the entire row by one step and subtract the rotated row from the original. All middle terms cancel. Only the two ends remain.

```math
(1-e^{i\delta})S=1-e^{iN\delta},\qquad
 |S/N|\le\frac{2}{N|1-e^{i\delta}|}.
```

The denominator must be nonzero. Turn a whole revolution before each mark and all five still point right. Hundreds of turns between samples make no difference if we land at the same angle. This is how sampling can mislead us.

The disk phases are harder. Traveling across a gap of $`l`$ slots takes a distance $`2R\sin(\pi l/N)`$. The turn from one entry to the next changes with $`l`$. No single $`\delta`$ works throughout the sum.

Split the gaps into intervals. Where all turns stay away from full revolutions, write arrow $`z_l`$ as $`z_l=(z_l-z_{l+1})/(1-e^{i\delta_l})`$. Add the differences. Besides the ends we must now pay for the total variation of the reciprocal denominators. This is summation by parts. Where the arrows nearly agree, the denominators are too small and we need a different estimate of the interval's length.

Section 10.2 of the high-school reader calculates chords and arcs for this interval. From §8.3 of the proof guide we have a harder problem. The input around the ring may be chosen to make the agreement as strong as possible.

**Write out the cancellation.** Set $`a_l=1/(1-e^{i\delta_l})`$. Try just three steps.

```math
\sum_{l=1}^3 a_l(z_l-z_{l+1})
 =a_1z_1+(a_2-a_1)z_2+(a_3-a_2)z_3-a_3z_4 .
```

Equal $`a_l`$ make both middle terms disappear. Slowly varying ones leave only two small differences there.

**Where this helps**　School [29](school.en.md#folio-29) [31](school.en.md#folio-31) [39](school.en.md#folio-39) · College [34](college.en.md#folio-34) [35](college.en.md#folio-35) [37](college.en.md#folio-37) · Guide [27](proof.en.md#folio-27) [28](proof.en.md#folio-28) [29](proof.en.md#folio-29) [33](proof.en.md#folio-33)

<a name="lesson-21"></a>

## 21　Does squeezing a beam make it a single direction?

Spread one kilogram of sand uniformly on a circular track. Sweep it up and use just a tenth of the track. The density increases tenfold. Restrict it to one hundredth and the density grows a hundredfold. Take the circumference as one unit.

| Width | Density | Mass | Integral of squared density |
|---|---|---|---|
| 1 | 1 | 1 | 1 |
| 0.1 | 10 | 1 | 10 |
| 0.01 | 100 | 1 | 100 |

Assign the entire kilogram to one point. The point itself now has positive mass, called an **atom**. Write $`\delta_d`$ for a unit point mass. Changing the value of an ordinary function at one point to a million leaves its integral unchanged because a point has zero length. A point mass integrates by a different rule, $`\int f\,d\delta_d=f(d)`$.

Let the track represent all incident directions. The point mass produces $`e^{ikd\cdot X}`$. Instead distribute mass 1 over directions within $`\epsilon`$ radians of $`d`$. How different could the field be? The straight distance between unit directions is at most the length of the arc between them. For $`|X|\le R`$,

```math
|e^{ik\omega\cdot X}-e^{ikd\cdot X}|
 \le k\,|\omega-d|\,|X|\le kR\epsilon .
```

The first step bounds a chord on the unit circle by the angle swept out. Average this inequality and the right side stays the same. In a fixed room the two fields become hard to distinguish. Yet the last column in our table keeps growing. The limit does not give a square-integrable angular density representing that single point mass.

Section 13.3 of the proof guide asks two questions. How close do the fields look in a room? Does the input space even contain the proposed limit?

**Enlarge the room.** Set $`k=1,\epsilon=0.001`$. At radius 10 the bound is 0.01. At radius 10,000 it becomes 10, weaker even than the trivial bound of 2 between two unit arrows. The estimate works in any fixed room but provides no uniformly small bound across the plane.

**Where this helps**　School [21](school.en.md#folio-21) · College [32](college.en.md#folio-32) · Guide [7](proof.en.md#folio-07) [39](proof.en.md#folio-39)

<a name="lesson-22"></a>

## 22　How does control theory find an arrow we can never see?

Put numbers $`x,y`$ in two identical boxes. A meter shows only their sum $`s=x+y`$. If it reads 7, the numbers might be 2 and 5, or 3 and 4. To learn another fact you might read the meter again. If nothing has changed, you still see 7.

Now press a button that reverses the sign in the second box only. Read $`t=x-y`$. If this time you see $`-3`$, then

```math
x=(s+t)/2=2,\qquad y=(s-t)/2=5 .
```

Control theory calls this question **observability**. Given the rules for how a system changes, can a sequence of readings determine its initial state? Subtract two possible initial states. Now we only need to ask which changes in the initial state can remain invisible forever.

Add a third box $`z`$ outside the meter's range. The button never transfers anything from it into the other boxes. Press as often as you like and you will never recover it. In coordinates, the differences missed at the first reading are $`(a,-a,b)`$. Those missed twice are $`(0,0,b)`$. The third reading misses the same ones. **The invisible dimension falls from two to one, then stops.**

Now the meter reads the difference of the far fields of two obstacles under the same illumination. Multiply the angular input for a beam at $`d=e^{i\alpha}`$ by $`e^{i\theta}`$. This gives just $`e^{i\alpha}\delta_d`$. A zero difference remains zero after multiplication by a constant. Repeating the operation can never send this beam to another direction.

The button helps us analyze a linear operator. The experiment supplies one illumination. Sections 13.2 through 14.1 of the proof guide separate this analogy from the physical construction. What we actually change is the obstacle.

**Change the button.** Cycle the contents of the three boxes to the left. The readings become $`x+y,y+z,z+x`$. Add the first and last, then subtract the middle to get $`2x`$. Recover the other entries in turn. The new operation reveals the previously hidden variable. Recoverability depends on the action available.

**Where this helps**　School [42](school.en.md#folio-42) · Guide [38](proof.en.md#folio-38) [42](proof.en.md#folio-42)

<a name="lesson-23"></a>

## 23　Before calling feedback small, which quantities are we comparing?

A meter on a mixing desk moves by just 0.01. Does that tell you how a slight change in input affects the output? Try the line $`y=100x`$. An input of 0.0001 gives only 0.01, yet changes are amplified a hundredfold. Measure **the ratio of the difference in outputs to the difference in inputs**.

Now let a signal travel in two stages. From microphone to speaker, differences grow by a factor of 20. From speaker back to microphone, at most 0.01 of that difference survives. The round trip leaves at most $`20\times0.01=0.2`$ of the original change. One leg can amplify and the whole loop can still converge.

Try $`u=p+Tu`$ with external input $`p`$. Guess $`u_0`$, then evaluate the right side repeatedly. If $`\|Tx-Ty\|\le0.2\|x-y\|`$ for every pair of inputs, the same $`p`$ cancels when we subtract.

```math
\|u_{j+1}-u_j\|\le0.2\|u_j-u_{j-1}\| .
```

The external signal can be strong. What shrinks is the difference caused by a change. This helps explain how the array can deliver a useful field and still have controlled feedback.

In the paper, first fix the target amplification $`M`$. The effect of the array on the center may depend on $`M`$. Scattering from the center decays by $`1/\sqrt R`$ on the way to radius $`R`$. Only after estimating interactions within the array can we bound the gain for this trip by $`C_M/\sqrt R`$. Pick $`R>4C_M^2`$ to make that bound smaller than one half.

We must also compare slightly different central walls. An estimate for one wall alone would take us back to the single meter reading. Section 12.2 of the undergraduate reader subtracts the equations for two shapes and locates the term to control.

**Try the opposite case.** With $`T(x)=-2x`$ and input 3 the equation $`x=3-2x`$ plainly has solution 1. Iterate from 0 and obtain $`3,-3,9,-15,\ldots`$, moving farther away. Small gain suffices for this algorithm to work. Failure of that estimate cannot rule out the existence of a solution.

**Where this helps**　School [37](school.en.md#folio-37) [38](school.en.md#folio-38) · College [41](college.en.md#folio-41) [42](college.en.md#folio-42) · Guide [34](proof.en.md#folio-34) [35](proof.en.md#folio-35)

<a name="lesson-24"></a>

## 24　How do we read a mathematical statement in Lean?

Make a table with two rows, one per illumination. In each row you can choose a pair of objects the receiver cannot distinguish. Use A and B in the first row, C and D in the second. Take A and B to the second row and you might tell them apart immediately. Try reading these two orders.

```math
\forall(k,d)\ \exists(D,E)\qquad\qquad
 \exists(D,E)\ \forall(k,d).
```

On the left you receive the wavenumber and direction first, then choose the objects. On the right you choose a pair first and require it to work for every illumination. The counterexample here establishes the left statement. Exchanging the quantifiers changes the question.

**How does formal verification address this?** First define which objects qualify, what makes a function a physical solution for an object, and how to read off the far field. Then write a derivation. A program checks whether the rules let that derivation produce the declared conclusion. This program is the Lean kernel. A reader still needs to check that the original statement expresses the intended question.

You can inspect three things without reading the entire source tree. Open the [real-coordinate statement](../lean/check/Neutral.lean). Find uniqueAt to see which objects the two solutions can use at the same wavenumber and direction. Find solves to check whether the zero boundary condition concerns the scattered field or the total field. Finally follow answer into collision. What has already been chosen when $`D,E`$ appear? How many copies of $`s,F`$ are chosen in total?

Here the same scattered field $`s`$ and the same far field $`F`$ meet the requirements for both obstacles. The regions where the equation must hold differ. The function in the common exterior is identical.

**Close the book and try one objection.** Could someone erase the golden disks from the picture and claim a counterexample for a single connected object? Removing the disks changes the illumination at the center. The equations used to choose the walls no longer apply unchanged. This is the central limitation of the construction.

**Where this helps**　School [41](school.en.md#folio-41) [43](school.en.md#folio-43) · College [40](college.en.md#folio-40) · Guide [36](proof.en.md#folio-36) [43](proof.en.md#folio-43)
