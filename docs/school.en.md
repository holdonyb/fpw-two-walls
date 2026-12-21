# Where could you put a wall?

[中文](school.zh.md) · [PDF](school.en.pdf) · [TeX](tex/school.en.tex) · [Index / 目录](README.md) · [Lab · download and open](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/lab.html) · [Worked examples](../tools/worked_examples.py) · [Background lessons](background.en.md) · [Collected edition with return links](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/volume.en.pdf)

<a name="folio-01"></a>

Suppose I claimed I could more than triple the cross-sectional area of an object and you would hear no change at all, even if you listened from every direction. You would probably want to know what I was allowed to change.

Let's settle the rules first.

The source stays put. It sends a train of straight waves from the left at a fixed frequency, direction and amplitude. Seen from above, the crests are parallel vertical lines moving to the right.

You get to place the receivers. Listen from every direction at a great distance. In each direction you can tell how strong the oscillation is and how early or late its peaks arrive. Your instruments are ideal. No difference is too small to detect.

**How could swapping an object possibly go unnoticed?**

How much of what you hear comes from the source itself? Imagine a room stretching to infinity. First clear it and make a recording. Then put in the object and record again. Subtract the two readings at the same receiver at the same instant. You have isolated the change caused by the object.

We call the change the scattered wave. The original wave is the incident wave. Their sum is the total wave that the receiver hears. The scattered wave fades with distance. Remove the known spreading and travel delay at great distances and keep the strength and phase in every direction. This whole record is the far field.

Would the two objects both have to scatter nothing? Try these imaginary readings, all at one spot.

| Time | Empty | With A | With B | Extra reading in each trial |
|---|---|---|---|---|
| Start | 9 | 13 | 13 | $`13-9=4`$ |
| A quarter cycle later | −4 | −3 | −3 | $`-3-(-4)=1`$ |

The receiver can tell whether something is present but cannot tell A from B. We want to do this in all directions at once.

One more rule matters. We may place several separate objects in each experiment. We will keep the same ring of tiny disks and change only the central object. It is the central area that more than triples. Soon you will be able to work out where the ratio comes from.

Here is the first puzzle. If you already knew the sound everywhere in the air, where could you add material so that the remaining air could keep doing exactly what it did before?

[↗ Background 03 · Far fields](background.en.md#lesson-03)

<a name="folio-02"></a>

## Why does a turn have length 6.28?

Wrap string once around a can of radius one. Cut it and straighten it. Its length is $`2\pi`$, about 6.28. Travel half that length around the can and you turn $`180^\circ`$. Travel a quarter of it and you turn $`90^\circ`$. The arc length divided by the radius gives a measure of angle in **radians**.

| Turn | Degrees | Radians | Time elapsed for the sound |
|---|---|---|---|
| Eighth | $`45^\circ`$ | $`\pi/4`$ | One eighth of a period |
| Quarter | $`90^\circ`$ | $`\pi/2`$ | One quarter of a period |
| Half | $`180^\circ`$ | $`\pi`$ | Half a period |
| Full | $`360^\circ`$ | $`2\pi`$ | One period |

Why measure time this way? A tuning fork vibrating 440 times a second returns to its starting state every $`1/440`$ second. What interests us is how far it has got through the current cycle. Multiply the number $`s`$ of seconds by 440 and then by $`2\pi`$ to get the angle $`t`$. After $`1/1760`$ second, $`t=\pi/2`$. The same table can now serve for notes of different pitches.

We can choose a unit of length too. For a plane wave, the distance from one crest to the next at a fixed time is the wavelength. Imagine a wavelength of 60 centimetres. Divide it into $`2\pi`$ units of about 9.55 centimetres each. We will use one of those units for length. Walk 15 centimetres along the direction of travel and you have moved $`\pi/2`$ units, one quarter of a wavelength.

So both $`x=\pi`$ and $`t=\pi`$ express half a turn. The first means walking half a wavelength in the direction of travel. The second means waiting half a period. We can always convert back to centimetres and seconds. To check $`\sin(\pi/2)`$ on a calculator, switch it to RAD mode. It should give 1.

[↗ Background 02 · Phase](background.en.md#lesson-02)

<a name="folio-03"></a>

## A very misleading kind of silence

Tap a table gently. A tap contains many sounds. Keep just one pure tone, like that of a tuning fork.

As sound passes your ear, the air gets slightly compressed and then relaxes. Take ordinary pressure as the baseline. Write $`P`$ for the tiny increase or decrease. When $`P=0`$, the air and the ordinary pressure are both still there.

Measure one whole cycle as $`2\pi`$. Suppose that at points A and B the readings are

```math
P_{\rm A}(t)=3\cos t,\qquad P_{\rm B}(t)=3\sin t .
```

Pause at $`t=0`$. Point B is quiet. Could we put a wall through B if its pressure change had to stay zero?

| Time elapsed | A | B |
|---|---|---|
| Start | 3 | 0 |
| Quarter cycle | 0 | 3 |
| Half cycle | −3 | 0 |
| Three quarters | 0 | −3 |

Half the entries in each column are zero. Neither point qualifies.

Add a point C with reading $`3\cos t+4\sin t`$. We have added two oscillations of the same frequency, a quarter cycle apart. Use the table to read off $`3,4,-3,-4`$ for C. Suppose I give you just the first two numbers, 3 and 4. Can you predict the value one eighth of a cycle after the start?

Here $`t=\pi/4`$. The sine and cosine both equal $`\sqrt2/2`$, giving

```math
P_{\rm C}(\pi/4)=(3+4)\frac{\sqrt2}{2}.
```

Notice what we just did. At a known single frequency, two readings were enough to compute every other one. The interval matters. Half a cycle later the reading simply changes sign. Look at B to see how easily it could have fooled us.

Now take that experience to a whole picture of the sound.

[↗ Background 02 · Phase](background.en.md#lesson-02)

<a name="folio-04"></a>

## Test your answer on two pictures

These two pictures of a sound wave were taken a quarter of a cycle apart. Warm colours mean the pressure is above its resting value. Cool colours mean it is below. The white lines mark places where the difference is zero. You may build a wall along one of those lines, provided the pressure there will stay at its resting value forever. **Would you trust the dashed line? Which solid circle would you choose?**

![Two readings of the same reference wave a quarter cycle apart, on one scale. The dashed diameters move. Both solid circles stay at zero.](figures/quadrature.en.png)

*Two readings of the same reference wave a quarter cycle apart, on one scale. The dashed diameters move. Both solid circles stay at zero.*

Put a finger on the upper half of the vertical dashed line, away from either circle. Find the same spot in the other picture. Its colour has changed. Now try a point on a circle. Both readings vanish all the way around either circle.

Why can we get away with just two readings? The sound has a single frequency. In convenient units of time, the change in pressure at any one spot takes the form

```math
P(t)=A\cos t+B\sin t.
```

At time zero we read $`A`$. At time $`\pi/2`$ we read $`B`$. If both vanish, we have settled the value for every future instant. That is what makes the circles so special.

We made these pictures using a wave that is easy to calculate. The actual experiment allows only a train of straight wavefronts coming from one direction. How could we ever get two closed curves like these out of that?

[↗ Background 02 · Phase](background.en.md#lesson-02)

<a name="folio-05"></a>

## 1　Would anyone hear us fill in the space between the curves?

Try a stretched string first. It moves according to $`y(x,t)=\sin x\cos t`$. Where can you pin it down and let the part to the right carry on exactly as before? Both $`x=\pi`$ and $`x=2\pi`$ work. They never move. Pin the string at $`x=\pi/2`$ as it passes the middle at $`t=\pi/2`$, and the trouble starts a moment later.

In our sound model a **sound-soft** wall keeps the pressure at its resting value. A pin on a string becomes a whole wall in the plane. Look down on these two experiments.

![Only the central filling changes. The fields agree at X and everywhere else in the common exterior. The gold disks are schematic in number, radius and spacing.](figures/samefield.en.png)

*Only the central filling changes. The fields agree at X and everywhere else in the common exterior. The gold disks are schematic in number, radius and spacing.*

In A, the solid region $`H`$ and the gold disks are obstacles. The dashed line is still in the air. Suppose it happens to stay at zero forever. Fill the centre up to that line to make the larger region $`O`$ in B.

**Watch the white dot $`X`$.** Cut the newly filled part out of the first solution and keep the wave everywhere else. Its equation near the dot is unchanged. No little disk has moved. The new wall already has the required value. Far away, the wave still consists of the same incoming wave and a disturbance travelling out. For a given obstacle and incoming wave the model has exactly one physical solution. So the solution we kept must be the one for B. The reading at our dot stays the same, as do all the distant recordings.

We owe the reader one thing. How do we make the dashed line in A exist?

[↗ Background 01 · Boundaries](background.en.md#lesson-01)

<a name="folio-06"></a>

## 1.1　What exactly is soft about a sound-soft wall?

One part of the string analogy can fool us. A nail stops the string from moving. A thick steel plate in air would stop the air from passing through it, but the pressure next to the plate could still vary considerably. A sound-soft boundary pins the **pressure change** to zero.

Try a thought experiment in a long straight tube. Call its right end $`x=0`$. Send a wave $`\cos(x-t)`$ to the right. Follow a crest by keeping $`x-t=0`$. As time advances, the crest moves right. Which way does $`\cos(x+t)`$ travel? Keep $`x+t=0`$ and you find it moves left.

Require zero pressure change at the end. The incoming wave gives $`\cos t`$ there. To cancel it, the wave travelling back must give $`-\cos t`$. We can now guess a pair that work together.

```math
P(x,t)=\cos(x-t)-\cos(x+t)=2\sin x\sin t.
```

Substitute $`x=0`$. It works. Try $`x=-\pi`$. That works too. Shorten the tube and impose zero pressure change at $`-\pi`$. The same pair of waves still fits. Listen from a position left of $`-2\pi`$. Even the phase of the reflected wave is unchanged.

**Why is the plane so much harder?** In a tube one position at $`-\pi`$ cuts off the passage. In the plane a wave can go around on either side. Even ten thousand perfectly quiet points say nothing about the gaps between them. To fill a whole region we need a closed line without a gap.

To see where the two quiet circles came from, first learn to draw two readings as one picture.

[↗ Background 04 · Matching](background.en.md#lesson-04)

<a name="folio-07"></a>

## 1.2　Why do arrows suddenly enter a story about sound?

Remember the spot with readings 3 and 4? Draw it on squared paper. Walk three squares right and four up. Draw an arrow from the origin to your finishing point. Its length is $`5`$. Call its angle to the horizontal $`\alpha`$. The right triangle gives

```math
\cos\alpha=3/5,\qquad \sin\alpha=4/5 .
```

Put these numbers back into the reading. Use the cosine subtraction formula.

```math
3\cos t+4\sin t
 =5(\cos\alpha\cos t+\sin\alpha\sin t)
 =5\cos(t-\alpha).
```

Now the length and angle mean something. **Length 5** gives the highest possible reading, called the amplitude. **Angle $`\alpha`$** tells you where the first crest occurs in the cycle, called the phase. Starting at $`t=0`$, you reach the crest at $`t=\alpha`$.

Adding waves becomes easy too. A second wave $`-3\cos t+2\sin t`$ points three squares left and two up. Should we put it at the tail or the tip of the first arrow? At the tip. After walking along both, we are at $`(0,6)`$. Check the sum of the two waves. It is exactly $`6\sin t`$.

Why introduce $`i`$? It keeps the two numbers in separate places. Write $`(3,4)`$ as $`3+4i`$ and use the rule $`i^2=-1`$. Multiply the entire arrow by $`i`$.

```math
i(3+4i)=3i-4=-4+3i .
```

The tip moves from $`(3,4)`$ to $`(-4,3)`$. Draw it on squared paper and you will see a left turn of $`90^\circ`$. When we add and multiply complex numbers later on, we will often be joining arrows and turning them.

One last caution. The arrow records **pressure at one spot at two times**. An arrow pointing right says nothing by itself about which way the sound travels.

[↗ Background 02 · Phase](background.en.md#lesson-02)

<a name="folio-08"></a>

## 2　Give yourself an easier problem first

In the opening picture, start at the centre and walk straight to the right. Plot the pressure in the first snapshot against the distance you have walked. Here is the resulting curve. Mathematicians call it $`J_1(r)`$. You can learn about it just as you did when you first met a sine curve, by seeing where it crosses the horizontal axis.

![The first two positive zeros of the Bessel function of the first kind of order one bound the reference shell. This graph shows the radial factor of the local reference mode.](figures/radial.en.png)

*The first two positive zeros of the Bessel function of the first kind of order one bound the reference shell. This graph shows the radial factor of the local reference mode.*

**How do two crossings turn into two circles?** Lay a ruler along that walk. Turn it through an angle $`\theta`$. At the mark $`r`$ on the ruler, the two snapshots now give the pair of readings

```math
(A,B)=J_1(r)(\cos\theta,\sin\theta).
```

The pair in parentheses is an arrow of length one. Turning the ruler changes the direction of the arrow. The factor in front determines its length and flips it if the factor is negative. At the marks $`a\approx3.832`$ and $`b\approx7.016`$ you can swing the ruler all the way round and the arrow stays at zero.

We will write an arrow $`(A,B)`$ as $`A+iB`$, with $`i^2=-1`$, and write $`\cos\theta+i\sin\theta`$ as $`e^{i\theta}`$. Our picture now has a very short name, $`v_0=J_1(r)e^{i\theta}`$. When it appears again, think of the ruler.

**There is a tempting answer already.** Shine this wave on a disk of either radius. No scattered correction would be needed. But our instructions specify a plane wave arriving from the left. Its arrow has length one everywhere. Using the picture as our incoming wave would change the one part of the experiment we have to keep fixed.

Could we keep our source and make the wave resemble the picture just near the centre? How many decimal places of agreement do you think we would need?

[↗ Background 06 · Eigenvalues](background.en.md#lesson-06)

<a name="folio-09"></a>

## 2.1　Why is even one complete circle unusual?

Take a map and a red pen. Join the points where the first reading vanishes. Now use a blue pen for the second reading.

Try the simple case where the first reading is the horizontal coordinate $`x`$ and the second is the vertical coordinate $`y`$. Red gives the vertical axis. Blue gives the horizontal axis. A wall has to lie on both. That leaves just the origin.

Let's play a trick. Choose a radius $`a`$ and change the readings to

```math
A=x(x^2+y^2-a^2),\qquad B=y(x^2+y^2-a^2).
```

What will the two pens draw this time?

Start with red. A product vanishes whenever either factor vanishes. As well as $`x=0`$, draw $`x^2+y^2=a^2`$. Blue gives $`y=0`$ and exactly the same circle. The pens now agree all the way around.

Multiply both readings again by $`x^2+y^2-b^2`$. There is your second circle.

These were exercises in finding zeros. We did not ask the polynomials to obey a wave equation. But they suggest a way to look for a sample. Try to write both readings as one common radial factor times two different directional numbers. The $`J_1(r)`$ from the previous page can do that job and make the result obey the wave equation.

While we're here, finish the calculation from the first page. The areas of the reference disks have ratio

```math
\frac{\pi b^2}{\pi a^2}
 =\left(\frac{7.015586\ldots}{3.831705\ldots}\right)^2
 \approx 3.35 .
```

Both circles will eventually change a little. Why can we still claim a factor of more than three? Even if the small circle grows outwards and the large one moves inwards by $`0.05`$, the worst ratio is at least $`((b-0.05)/(a+0.05))^2>3.2`$. We can keep both walls that close to their reference circles. This compares the central regions alone. There are still the tiny disks common to both experiments.

Let's see how easily a common zero can be lost.

[↗ Background 06 · Eigenvalues](background.en.md#lesson-06)

<a name="folio-10"></a>

## 2.2　Can we draw that graph ourselves?

You might be looking for a $`J_1`$ button on your calculator. Most calculators do not have one. We can use a rule for adding numbers instead.

```math
J_1(r)=\frac r2-\frac{(r/2)^3}{1\times2}
 +\frac{(r/2)^5}{(1\times2)(2\times3)}
 -\frac{(r/2)^7}{(1\times2)(2\times3)(3\times4)}+\cdots .
```

You need not keep calculating those long denominators. Start with $`r/2`$. To get from term 1 to term 2, multiply by $`-(r/2)^2/(1\times2)`$. To get from term 2 to term 3, change the denominator to $`2\times3`$. Next use $`3\times4`$, and so on.

Take $`r=2`$. At each step we divide by a small integer and flip the sign.

| Through term | Number added | Running sum |
|---|---|---|
| 1 | $`1`$ | 1 |
| 2 | $`-1/2`$ | 0.5 |
| 3 | $`1/12`$ | 0.583333 |
| 4 | $`-1/144`$ | 0.576389 |
| 5 | $`1/2880`$ | 0.576736 |

The next term is smaller by a factor of 30. The terms here keep shrinking and alternate in sign. The result lies between the current sum and the next one. We can plot the graph using this [Bessel series](https://dlmf.nist.gov/10.2.E2). Try $`r=3.8`$ and $`3.9`$, keeping more digits and adding more terms. You get about $`0.0128`$ and $`-0.0272`$. There is at least one zero between them. Subdivide to locate it more precisely.

Who decided that we had to add these particular numbers? [Section 2 of the undergraduate reader](college.en.md) puts the series into the equation and finds that the terms are forced to follow this rule. Section 6 here offers another route. A whole ring of plane waves from different directions adds up to this curve.

Now that we have a calculator, let us make the question harder. When we get a very small number, can we treat it as zero?

[↗ Background 07 · Bessel waves](background.en.md#lesson-07)

<a name="folio-11"></a>

## 3　One hundred decimal places can still miss zero

Try making $`x+0.001`$ zero. The real number $`-0.001`$ does the job. Now try

```math
x+0.001+10^{-100}i=0.
```

You could change $`x`$ for the rest of your life. The second reading would stay at $`10^{-100}`$. The diagram exaggerates the gap so you can see it.

![The axes record two readings at a point. The open circle is the target. A horizontal adjustment can miss it for every setting.](figures/miss.en.png)

*The axes record two readings at a point. The open circle is the target. A horizontal adjustment can miss it for every setting.*

An extra variable $`y`$ that could change the second reading to $`10^{-100}+y`$ would solve the problem. But two knobs can be useless too. If they only affect the same quantity $`x+y`$, the arrow can still move only left or right.

**Try two knobs that do help.** One click on the first moves the arrow two units to the right and one up. The second moves it one unit to the right. Your error is five units right and two up. How would you get back to the origin?

Turn the first knob back two clicks. You have removed both units of height and, along the way, four of the five units to the right. One backward click on the second knob takes care of the rest. The two knobs push in different directions. That is why it works.

Looking for a line of zero pressure, we can move a little along the radius. That usually gives us just one push. The proof gets a second push by making a rather expensive decision. **Let the real object at the centre change its shape too.**

[↗ Background 10 · Two controls](background.en.md#lesson-10)

<a name="folio-12"></a>

## 3.1　How does harmonic analysis separate a ring of readings?

Press two piano keys at once. The air at your ear still has only one pressure at each instant. How does a tuner know there are two notes?

Try this experiment. To find the size of a pattern with two rises around a ring, measure every $`45^\circ`$. Add a row for the standard ripple $`\cos(2\theta)`$. Multiply the rows entry by entry.

| Angle | 0° | 45° | 90° | 135° | 180° | 225° | 270° | 315° |
|---|---|---|---|---|---|---|---|---|
| Reading | 7 | 4 | 1 | 4 | 7 | 4 | 1 | 4 |
| Pattern | 1 | 0 | −1 | 0 | 1 | 0 | −1 | 0 |
| Product | 7 | 0 | −1 | 0 | 7 | 0 | −1 | 0 |

The ordinary average is 4. Where did the ripple go? The peaks and troughs cancelled. But the last row sums to 12. Multiply the standard pattern by itself. Four ones add to 4. So the measurements contain $`12/4=3`$ copies of this pattern.

You have done a piece of **Fourier analysis**. Pick a pattern, then measure how well the readings follow it. Try adding 100 to every reading. The last row still sums to 12. The positive and negative entries in the standard row cancel, so it cannot hear a uniform addition of 100.

Why exactly 3? Substitute $`4+3\cos(2\theta)`$ to check the table. The constant drops out. The part that moves in step with the pattern accumulates. If the peak moves to $`45^\circ`$, you must also test against $`\sin(2\theta)`$. Together the two measurements tell you the size and orientation of the bulge.

In place of pitch, we have counted oscillations per turn. This is **spatial frequency**. The sound still vibrates at the same rate per second. Eight samples have limits too. For example $`\cos(6\theta)`$ gives exactly the same entries here as $`\cos(2\theta)`$. The proof tests the readings continuously along the whole circle, for every ripple.

[↗ Background 05 · Fourier modes](background.en.md#lesson-05)

<a name="folio-13"></a>

## 4　Two walls with different jobs

Think of the outer wall as a pencil line on a transparent sheet. Only the inner object is there. At every point of the pencil line we take our two readings. We would like every arrow to be zero.

**Move the pencil line.** The sound stays as it was. We measure it somewhere nearby. In the perfect picture, moving along the radius changes the arrow along the ruler. If we call the direction of the ruler “right” at each point, this change can only directly affect the left-right reading.

**Change the object inside.** The new surface must be quiet. The old wave will generally fail that test, so the scattered wave changes. By the time the change reaches the pencil line it has acquired a phase of its own. It might alter the second reading. The real scattering problem keeps the inner surface at zero for us. We only have to make the outer line quiet.

One snag is that a push on the east side of the object can change a reading on the west side. We could undo every point we had just fixed. Try adjusting a whole pattern of ripples around the circle at once.

![The ripple is exaggerated. At right each harmonic has unit amplitude over one turn, with its real and imaginary parts shown separately. The last column gives the transfer magnitudes.](figures/split.en.png)

*The ripple is exaggerated. At right each harmonic has unit amplitude over one turn, with its real and imaginary parts shown separately. The last column gives the transfer magnitudes.*

The ripple on the left rises twice in one trip around the circle. Our reference arrow turns once on its own. Split the back-and-forth motion into two arrows rotating in opposite directions. One makes $`1+2=3`$ turns. The other makes $`1-2=-1`$, one turn backwards. On the way out they keep about 65% and 73% of their amplitudes.

That difference is useful. Two arrows that used to cancel perfectly in one direction can no longer do so all the way around. The proof checks the same fact for every nonconstant ripple. This is how we know that moving the real wall and moving the pencil line give us different ways to adjust the readings.

[↗ Background 09 · Moving points](background.en.md#lesson-09)

<a name="folio-14"></a>

## 4.1　Work out the 3 and the −1 in the picture

Suppose the east and west ends of the inner wall bulge out while north and south move in. Add a little multiple of $`\cos(2\theta)`$ to the radius. In the east the angle is zero and the cosine is 1. In the north the angle is $`90^\circ`$. Double it and the cosine becomes −1. In the west it is back to 1.

Now walk around the circle. Keep your ruler pointing outwards at angle $`\theta`$. Write $`\mathbf e(\alpha)`$ for a unit arrow in direction $`\alpha`$.

Before calculating, draw two half-length arrows. Turn one left by $`2\theta`$ from the ruler and the other right by the same amount. Which parts cancel?

The parts across the ruler point in opposite directions and cancel. The parts along it each contribute $`\cos(2\theta)/2`$. They add up to $`\cos(2\theta)`$. So

```math
\cos(2\theta)\,\mathbf e(\theta)
 =\tfrac12\mathbf e(\theta+2\theta)
  +\tfrac12\mathbf e(\theta-2\theta).
```

The two angles on the right are $`3\theta`$ and $`-\theta`$. That explains the numbers in the picture.

**Test the northeast point.** Take $`\theta=45^\circ`$. The arrows are at $`135^\circ`$ and $`-45^\circ`$. Their directions are opposite. At equal lengths they add up to zero. The left side vanishes too, since $`\cos90^\circ=0`$.

Now send the two contributions out. To isolate the effect of length, imagine that they still point in opposite directions when they arrive. Multiply half a unit by 0.6512 and 0.7330. Their lengths now differ by about 0.0409. Even with the best possible alignment for cancellation, something remains.

Propagation actually rotates each arrow as well. This calculation does not tell us that the second reading in the northeast equals 0.0409. It tells us why the two signals cannot still behave like an equal pair. [Section 3 of the undergraduate reader](college.en.md) restores the rotations and calculates how to set the size and orientation of a ripple to control the second reading.

[↗ Background 05 · Fourier modes](background.en.md#lesson-05)

<a name="folio-15"></a>

## 4.2　Can we really adjust the second reading? Show me a move

Even if the two arrows differ in length, what has that got to do with moving a wall? Let us finish the calculation with numbers chosen for easy arithmetic.

Turn every local ruler back to horizontal. The two arrows start at angles $`2\theta`$ and $`-2\theta`$ relative to it. They start half a unit long, so their vertical parts cancel. Suppose the first arrives half a unit long, the second a quarter unit long, with no additional turns for now.

| At the outer line | Horizontal reading | Vertical reading |
|---|---|---|
| First | $`0.50\cos(2\theta)`$ | $`0.50\sin(2\theta)`$ |
| Second | $`0.25\cos(2\theta)`$ | $`-0.25\sin(2\theta)`$ |
| Sum | $`0.75\cos(2\theta)`$ | $`0.25\sin(2\theta)`$ |

**Now move the wall.** Imagine a vertical excess of $`0.01\sin(2\theta)`$ and a correct horizontal reading. Let one unit of the east-west ripple on the inner wall cause the change in the last row. How many units do we need?

Divide the desired $`-0.01`$ by $`0.25`$. We need $`-0.04`$ units. The minus sign pulls in the places that would stick out. The vertical reading becomes

```math
(0.01-0.04\times0.25)\sin(2\theta)=0 .
```

What did that cost? We changed the horizontal reading by $`-0.04\times0.75\cos(2\theta)`$. Only now do we move the pencil line. Suppose a unit of motion adds a unit to the horizontal reading. Move it by $`0.03\cos(2\theta)`$ units. Now this reading also vanishes.

If the two arrows had equal length, what would the last column add up to? The vertical parts would cancel. We would be dividing by zero and this recipe would fail. Travel also rotates real waves, so the full calculation uses both orientations of the ripple. Our numbers illustrate the division of labour.

[↗ Background 10 · Two controls](background.en.md#lesson-10)

<a name="folio-16"></a>

## 4.3　Why can’t we stop after a hundred ripples?

Think of a wrinkled paper ring as a sum of ripples. First draw the average radius. Then add a rise and a fall in one turn, then two rises and two falls, then three. Two bulges can sit east and west, or northeast and southwest. You can change the orientation as well as the height.

Do we really need infinitely many? Add a small multiple of $`\cos(101\theta)`$ to a ring you have just adjusted. It averages out against each of the first hundred ripples. But due east the cosine is 1. Any nonzero multiplier leaves an error there.

The next problem is worse. Here is a simplified example based on the actual rate of decay. Suppose just $`0.546^n`$ of ripple number $`n`$ gets from the inner wall to the outer curve. The 0.546 comes from $`a/b`$. For $`n=100`$ the fraction is about $`5\times10^{-27}`$.

Would you feel safe if I told you the hundredth error on the outer circle was only $`10^{-12}`$?

Work backwards. To cancel it we would need to move the inner wall by about

```math
\frac{10^{-12}}{5\times10^{-27}}=2\times10^{14}.
```

Try doing that to an object of radius less than 4!

Now suppose that each outer error is at most $`0.546^n`$ times $`0.01/2^n`$. Undo the attenuation and we need to move only $`0.01/2^n`$. Even if all the ripples from $`n=1`$ onwards pile up in the same direction at the same point, the total movement is at most

```math
0.005+0.0025+0.00125+\cdots=0.01 .
```

What have we gained? We know **how the size of the error depends on the fineness of the ripple**. The proof needs a guarantee of this kind from the wave equation itself. The actual guarantee uses a sum of squares with extra weights to keep the curves smooth. [Sections 6 and 7 of the undergraduate reader](college.en.md) give the quantitative version.

[↗ Background 14 · Strip width](background.en.md#lesson-14)

<a name="folio-17"></a>

## 4.4　Does the old calculation still work after the walls move?

The 65% and 73% came from perfect circles. After a single move the inner wall is no longer circular. How could we possibly keep using the same calculation?

Here is a problem you can check on a calculator. Turning a dial by $`x`$ actually produces a change $`x+x^2`$. We want exactly 0.01. Looking only at what happens for a tiny turn, we would set the dial to 0.01. The actual change comes out at 0.0101. Too much.

Turn back by 0.0001 then. At 0.0099 we are a little short. Before discarding the old calculation, write down the rule we just used. **Use the true response to measure the error. Use the old calculation to convert the error to a turn of the dial.**

```math
x_{\text{new}}=x+\big[0.01-(x+x^2)\big]=0.01-x^2.
```

| Present setting | Actual change | Next setting |
|---|---|---|
| 0 | 0 | 0.01 |
| 0.01 | 0.0101 | 0.0099 |
| 0.0099 | 0.00999801 | 0.00990199 |

Could we leave the small range? Start anywhere between 0 and 0.01. The next position lies between 0.0099 and 0.01. Will two different guesses $`x,y`$ get closer? Compare the returned settings.

```math
|(0.01-x^2)-(0.01-y^2)|
 =|x+y|\,|x-y|\le0.02|x-y|.
```

A single step shrinks the distance by at least a factor of fifty. Apply this to successive guesses. The remaining changes add up to a finite amount, so the settings approach a limit. How much adjustment does that limit need? None. Write “next setting equals current setting” and you recover $`x+x^2=0.01`$.

The two-wall proof divides up the job the same way. It recomputes the field for the actual new object every time. The calculation for circles converts the error into a change of shape. The estimate in Section 4.3 keeps even fine wrinkles under control. One question remains. Is there a reading that even the calculation for circles cannot adjust?

[↗ Background 15 · Implicit maps](background.en.md#lesson-15)

<a name="folio-18"></a>

## 4.5　Two curves, so how can we be one control short?

Draw a circle of radius $`a`$ on a sheet of clear film and one of radius $`b`$ on another. With two pens you could make the first 1% wider and the second 2% smaller. But Section 4.3 exposed a difficulty. The pens can draw arbitrarily fine ripples. Certain fine errors on the outer line cost impossibly much to correct from the inside.

The proof draws both curves on **a single deformable grid**. Wrap it around the space between the circles and let it extend further out. Think of it as a drawing tool with rules. What can it draw? Here we only consider the initial effect of a tiny change.

For a ripple that goes up and down twice, it offers two operations. One becomes weaker as we go outwards. The other becomes stronger. Here are the approximate readings on the two circles, using the actual radius ratio $`a/b\approx0.546`$.

| One operation | Relative inner change | Relative outer change |
|---|---|---|
| A | 1 | 0.298 |
| B | 0.298 | 1 |

To keep the outer circle still, do A once and undo 0.298 of B. Inside we still have $`1-0.298^2`$. We can adjust the two curves separately. The numbers are coefficients of the two-ripple pattern. In particular, $`0.298`$ comes from $`0.546^2`$. In practice we take only a tiny fraction of a step.

**Now try a uniform change.** There are zero ripples, so both entries of 0.298 become $`0.546^0=1`$. Do A once and undo B once. Neither circle moves. Our drawing tool can only enlarge or shrink the whole picture together. A 1% enlargement moves the inner circle out about 0.038 and the outer one about 0.070.

This joint enlargement moves the measurement line and changes the wave sent by the inner object. Combining the two effects at the reference circles in the units of Section 5 gives a horizontal change of about $`0.0325`$ to first order and a vertical change of zero. [Sections 7 and 8.1 of the undergraduate reader](college.en.md) derive the table and the number.

That leaves a uniform vertical reading all around the circle. Our drawing tool has run out of controls. What other rule does the air itself obey?

[↗ Background 13 · Conformal maps](background.en.md#lesson-13)

<a name="folio-19"></a>

## 5　How do we get the very last reading down to zero?

Let us collect the readings left to adjust. Imagine recording both readings at regular intervals, always pointing your ruler outwards. Add each column and divide by the number of samples. Even after we remove all the ripples we might have two different averages left. As you walk around with your ruler, one error might always have the same size and direction relative to the ruler. Our coordinates change the average sizes of the two curves together. After every available adjustment we may still have a uniform up-down error. Call it $`c`$.

**What would happen if even a tiny bit of $`c`$ survived?** Look at the ring of air between the two curves. There is no source or absorber inside. Over a full cycle the net energy passing out must vanish. At the inner wall the pressure change is zero, so no net energy can cross there. The net flow across the entire pencil line must also vanish.

![One example of cancellation and one hypothetical residual with the reference derivative. The proof only needs a nonzero coefficient in the total flux.](figures/balance.en.png)

*One example of cancellation and one hypothetical residual with the reference derivative. The proof only needs a nonzero coefficient in the total flux.*

Ordinarily that would tell us very little. Energy could flow in on one side and out on the other. But by now all the uneven errors have gone. Only the same $`c`$ remains. With this special pattern, the net flow in the units of the paper equals

```math
-c\,K,\qquad K\ \approx\ 3.97 .
```

The number comes from how steeply the reference curve crosses zero at the outer circle. For sufficiently small changes to the walls, $`K`$ stays near that positive number. We now have $`0=-cK`$ with a factor $`K`$ that certainly cannot vanish. So $`c`$ must be **exactly zero**.

If we had tried conservation at the start, we could never have deduced silence at every point from zero net flow. We waited until there was just one number left.

This answers the question about precision. Get within a sufficiently small neighbourhood of the reference wave and the wall adjustment and conservation can take over. Now it is time to bring in the little disks.

[↗ Background 16 · Flux](background.en.md#lesson-16)

<a name="folio-20"></a>

## 5.1　Why can a single total catch that last error?

The 3.97 may still look mysterious. Let us find out exactly what goes into it.

Pick a point on the outer circle. The two snapshots give readings $`(A,B)`$. Move a tiny distance outwards and measure again. Take the change in each reading and divide by the distance. As the distance shrinks, the two rates approach a pair of numbers $`(C,D)`$.

In convenient units the average outward flow of energy per unit length of wall is

```math
AD-BC .
```

Where does this rule come from? You can take it as a physical law for now. Or try this calculation. Air accelerates outwards when pressure drops in that direction. If the outward rate of change of pressure is $`C\cos t+D\sin t`$, the oscillating part of the velocity is proportional to $`D\cos t-C\sin t`$. Multiply by the pressure $`A\cos t+B\sin t`$. Over a cycle, sine times cosine averages to zero. Each square averages to one half. That leaves $`(AD-BC)/2`$. Multiplying everything by 2 leaves the test for zero flow unchanged.

Rotate both arrows to the local ruler at each point. The number $`AD-BC`$ is the signed area of the parallelogram they span. Rotating them together preserves this area.

Call the slope of the graph in Section 2 at $`r=b`$ its crossing slope $`s`$. In the units chosen for $`c`$, the remaining reading is $`(0,cs)`$. On the reference picture the rate of change is $`(s,0)`$. Substitute and get $`-cs^2`$. Adding around the circle multiplies by its circumference $`2\pi b`$. The reference coefficient is

```math
K_0=2\pi b s^2\approx 2\pi\cdot7.016\cdot0.3001^2\approx3.97.
```

As the walls move, the length and the rates of change both vary, giving a new coefficient $`K`$. If we move the walls sufficiently little, a number close to 4 cannot suddenly turn into zero. That margin is exactly what we need.

[↗ Background 16 · Flux](background.en.md#lesson-16)

<a name="folio-21"></a>

## 6　Imagine a ring of loudspeakers

For a moment, put loudspeakers around a circle and aim them inwards. Give each one a starting arrow. As we go around the ring once, the arrows make one full turn too. The speaker on the right starts with an arrow pointing right. The one at the top points up. The other two point left and down.

What would you hear at the centre? Opposite arrows cancel because they travel equal distances. Walk a little to the right. The waves from the left and right travel different distances now and no longer cancel. The pair above and below still travel equal distances.

You can calculate the result for these four directions yourself. At the point $`(x,y)`$, use $`e^{iu}=\cos u+i\sin u`$. Add the four waves and divide by four.

```math
\frac{e^{-ix}+i e^{-iy}-e^{ix}-i e^{iy}}4
 =\frac{\sin y-i\sin x}{2}.
```

Both readings vanish only when $`\sin x=\sin y=0`$. So we have a grid of points, still a long way from a circle. Increase the number of directions from left to right below and see what happens around those points.

![Magnitude of the equally spaced angular average on one scale. Dashed circles mark the first two theoretical roots. The counts refer to quadrature directions only.](figures/design.en.png)

*Magnitude of the equally spaced angular average on one scale. Dashed circles mark the first two theoretical roots. The counts refer to quadrature directions only.*

In the limit of a continuous ring, rotating the whole arrangement simply turns every arrow through the same angle. The amplitude depends only on the radius. The average works out to $`-iJ_1(r)e^{i\theta}`$. The common factor $`-i`$ rotates all the arrows a quarter turn. It leaves the zero circles in place.

This thought experiment tells us what we want to send towards the centre. Now take away every loudspeaker. All we have is one plane wave from the left and a supply of passive disks whose sizes we can choose.

[↗ Background 21 · Point masses](background.en.md#lesson-21)

<a name="folio-22"></a>

## 6.1　Where did the minus sign on the right come from?

The right speaker started with an arrow pointing right. Why did its term become $`e^{-ix}`$? And why is there another minus sign in front of the term from the left?

Use the centre to set the clocks. All four paths to the centre have length $`R`$. Subtracting $`R`$ from every path keeps their relative timing. In our units one extra unit of travel turns the arrow by one radian. An extra $`2\pi`$ turns it all the way round.

Stand a little to the right, at $`(x,0)`$. Start with two straight paths.

| Source | Starting arrow | Distance | Extra distance | Arrival arrow |
|---|---|---|---|---|
| Right | $`1`$ | $`R-x`$ | $`-x`$ | $`e^{-ix}`$ |
| Left | $`-1`$ | $`R+x`$ | $`x`$ | $`-e^{ix}`$ |

The minus signs come from different places. One path got shorter. The other arrow started backwards. Add the two terms. The horizontal parts disappear and the vertical parts give $`-2i\sin x`$.

From above, the distance is $`\sqrt{R^2+x^2}`$. Take $`R=100,\ x=1`$. How much longer than 100 is that?

```math
\sqrt{100^2+1}-100
 =\frac{1}{\sqrt{100^2+1}+100}\approx0.005 .
```

The path from below gains the same 0.005. The starting arrows were opposites, so they still cancel. Move to $`(x,y)`$. For a distant ring the upper path shortens by nearly $`y`$ and the lower one lengthens by nearly $`y`$. These are the other two terms $`ie^{-iy}`$ and $`-ie^{iy}`$.

In the four-term formula we have dropped tiny errors in distance. The farther the ring, the smaller these errors over a fixed region near the centre. So our calculation is exact for **plane waves from four directions**. Real disks give curved waves. The proof keeps track of the resulting error.

The path supplies the turn on the way in. Who is going to supply the starting arrow?

[↗ Background 03 · Far fields](background.en.md#lesson-03)

<a name="folio-23"></a>

## 6.2　How can eight directions already give 0.5766?

In Section 2.2 a sum of fractions gave about 0.5767 for $`J_1(2)`$. Let us start somewhere quite different. Pick eight directions on the ring of imaginary loudspeakers in Section 6. What reaches the point $`(2,0)`$?

We multiplied the plane wave from the right by $`e^{-ix}`$. What about a wave coming in diagonally? The projection of $`(2,0)`$ onto direction $`\alpha`$ is $`2\cos\alpha`$. The trip turns the arrow by $`-2\cos\alpha`$. Including the initial arrow $`e^{i\alpha}`$, the angle on arrival is $`\alpha-2\cos\alpha`$.

Pair the directions $`\alpha`$ and $`-\alpha`$, one above and one below. The travel distances agree. Initially their vertical parts cancel. The average per direction is equivalent to starting with $`\cos\alpha`$ and rotating through $`-2\cos\alpha`$. Finally multiply by $`i`$ to undo the $`-i`$ of Section 6. The horizontal part is $`\cos\alpha\sin(2\cos\alpha)`$.

| Directions | Count | Horizontal part per direction after pairing |
|---|---|---|
| Left and right | 2 | $`\sin2`$ |
| Top and bottom | 2 | 0 |
| Four diagonals | 4 | $`\sin(\sqrt2)/\sqrt2`$ |

Take the average. The vertical parts from the two halves cancel.

```math
\frac{2\sin2+4\sin(\sqrt2)/\sqrt2}{8}
 \approx 0.576552 .
```

Four directions gave only $`\sin2/2\approx0.454649`$. With 16 directions we get 0.57672481. Two calculators seem to be saying the same thing. But why should a match in a few decimal places mean they agree all the way?

[↗ Background 05 · Fourier modes](background.en.md#lesson-05)

<a name="folio-24"></a>

## 6.3　The same fractions were inside both calculators

Replace 2 by any distance $`r`$. Angle brackets will mean an average over the whole circle. Borrow the formula $`\sin u=u-u^3/6+u^5/120-\cdots`$ and set $`u=r\cos\alpha`$.

```math
\langle\cos\alpha\sin(r\cos\alpha)\rangle
 =r\langle\cos^2\alpha\rangle
 -\frac{r^3}{6}\langle\cos^4\alpha\rangle
 +\frac{r^5}{120}\langle\cos^6\alpha\rangle-\cdots .
```

How do we average those powers? Add two arrows turning in opposite directions and divide by two to get $`\cos\alpha=(e^{i\alpha}+e^{-i\alpha})/2`$. Write down four copies of this bracket and multiply.

Pick one arrow from each bracket. There are $`2^4=16`$ ways. If we pick three forward turns and one backward turn, we get an arrow making two turns. On a full circle this arrow favours no direction and has average zero. Only **two turns each way** give an arrow pointing right throughout, with average 1. There are six ways to choose two of four positions. The mean of the fourth power is therefore $`6/16`$.

The same count gives $`2/4`$ for the square and $`20/64`$ for the sixth power. So we have

```math
r\frac24-\frac{r^3}6\frac6{16}
 +\frac{r^5}{120}\frac{20}{64}-\cdots
 =\frac r2-\frac{r^3}{16}+\frac{r^5}{384}-\cdots .
```

The first three terms agree with Section 2.2. The count keeps working. Out of $`2j`$ brackets we must pick $`j`$ forward arrows. [Section 9.1 of the undergraduate reader](college.en.md) gives the general count. For fixed $`r`$, the tail of the sine series becomes uniformly small for $`|u|\le r`$, so we may average the terms separately.

We now know how to assemble the reference wave from many directions. Return to the original difficulty. What can we do with just one incident wave and none of these loudspeakers?

[↗ Background 07 · Bessel waves](background.en.md#lesson-07)

<a name="folio-25"></a>

## 7　What if we can change lengths but cannot turn the arrows?

The position of a disk determines whether the wave hits it at a peak, a trough or somewhere in between. We cannot tell it to sound a little earlier. For very small disks there is a common phase shift in the leading wave they send back. Changing the radius mainly changes the strength. Put aside that common turn.

What matters is how far each arrow is from its own intended direction. Turn each target to the right for a moment. Imagine four actual arrows now pointing right, up, left and down. You may give each one a length between 1 and 3. **Can you make their sum point to the right?**

![In coordinates relative to each target, the vertical contributions still cancel. The horizontal ones now leave 2. This is arithmetic with four phases.](figures/arrows.en.png)

*In coordinates relative to each target, the vertical contributions still cancel. The horizontal ones now leave 2. This is arithmetic with four phases.*

Make the helpful arrow longer and the one fighting it shorter. Leave the other two alone. The lengths change from $`2,2,2,2`$ to $`3,2,1,2`$. The sum is 2 to the right. Divide by four and **half a unit survives on average**.

What would you do with an arrow that missed by $`60^\circ`$? Its projection on the target direction is $`\cos60^\circ=1/2`$. We added one for perfect alignment, zero for a right angle and minus one for an arrow facing backwards. Try adding the projection itself.

```math
h=2+\cos\delta .
```

That gives 2.5 at $`60^\circ`$ and 1.5 at $`120^\circ`$. Starting from 2 makes the answer positive at every angle.

There is a catch. We took that average relative to each arrow's own target. Out in the plane those targets all point in different directions. Before turning back, try deriving that cosine without using projections.

[↗ Background 17 · Modulation](background.en.md#lesson-17)

<a name="folio-26"></a>

## 7.1　Could you have guessed the cosine another way?

Imagine a factory that accepts two instructions for each disk. Tell it how far to turn the arriving arrow and by what factor to stretch it. What would you order?

Take the disk at the top. Its horizontal coordinate is zero, so the incoming arrow points right. We want it to point up. Write “turn through $`90^\circ`$, keep the length”. Elsewhere call the current angle $`\phi`$ and the desired angle $`\theta`$. Write “turn through $`\theta-\phi`$, keep the length”.

Multiplying by $`e^{i\delta}`$ turns an arrow through $`\delta`$. You can check that with the addition formulas from trigonometry. Start with a unit arrow at angle $`\phi`$ and multiply out.

```math
(\cos\phi+i\sin\phi)(\cos\delta+i\sin\delta)
 =\cos(\phi+\delta)+i\sin(\phi+\delta).
```

Set $`\delta=\theta-\phi`$ and the right side is the target. The ideal order is a complex number, $`\cos\delta+i\sin\delta`$.

Now the factory calls back. You can choose only the size. Once we take out the common propagation and scattering factors, the leading weight it can supply is a positive number.

**Take the order apart.** Keep the real part $`\cos\delta`$. When it is negative we still have a problem. Add the same 2 to every order. Now all the weights lie between 1 and 3. We have found $`2+\cos\delta`$ again.

You ought to feel uneasy. We crossed out the entire $`i\sin\delta`$ part and added a rather large 2 to every order. The revised order for the disk at the top says 2. All we did there was lengthen an arrow pointing right. It still does not point up.

So the question has changed. Could that missing pattern of directions emerge when we put all the disks together?

[↗ Background 17 · Modulation](background.en.md#lesson-17)

<a name="folio-27"></a>

## 7.2　Why multiply waves in a radio?

Leave the disks for a minute. Our message is just a slow oscillation $`m(t)=\cos(2t)`$. We have a fast wave $`\cos(100t)`$. Make the height of the fast wave follow the message. This is one form of **amplitude modulation**. The fast wave carrying the message is called the carrier.

Try sending $`m(t)\cos(100t)`$. Who can get the message back? A receiver that knows the carrier’s timing can multiply by it again. Use $`\cos^2 u=(1+\cos(2u))/2`$.

```math
m(t)\cos(100t)\cos(100t)
 =\tfrac12 m(t)+\tfrac12 m(t)\cos(200t).
```

There is the half unit again. The first term is half the original message. The second still oscillates rapidly. Keep the slow changes and filter out the fast ones to recover the message. For an extra step, turn the second product into a sum. The frequencies are 198 and 202, both far from 2. This is an example of [synchronous demodulation](https://ocw.mit.edu/courses/res-6-007-signals-and-systems-spring-2011/a774c49855ba6bfe7266943eb8b5bc41_MITRES_6_007S11_lec13.pdf).

Back at the disks there is only one sound frequency throughout. Replace the time axis by **position as we walk around the ring**.

| Communication experiment | Disk experiment |
|---|---|
| Message varies slowly in time | Target arrow turns once around the ring |
| Rapidly oscillating carrier | Incoming phase set by horizontal position |
| Multiply two quantities | Each disk weights the arrow it receives |
| Receiver keeps slow changes | Waves from many disks add near the centre |

There is a difference at the last step. A radio can have a filter designed for the purpose. Here the waves have different distances to travel. We still have to check that the natural addition of waves keeps the message we want.

[↗ Background 17 · Modulation](background.en.md#lesson-17)

<a name="folio-28"></a>

## 8　Where does the half unit go?

A disk at angle $`\theta`$ should contribute a starting arrow $`e^{i\theta}`$. The incoming wave gives it $`e^{i\phi}`$. The difference in angles is $`\delta=\theta-\phi`$. The disk has horizontal coordinate $`R\cos\theta`$. The incoming arrow turns one radian for each unit to the right, so $`\phi=R\cos\theta`$.

Multiply our weight by the actual arrow. The only trick we need is to take two unit arrows rotated in opposite directions. Their vertical components cancel and their horizontal components add up to twice the cosine.

```math
\cos\delta=\frac{e^{i\delta}+e^{-i\delta}}{2}.
```

```math
(2+\cos(\theta-\phi))e^{i\phi}
 =2e^{i\phi}+\frac12 e^{i\theta}+\frac12 e^{i(2\phi-\theta)}.
```

There it is in the middle. Half a unit, pointing in each disk's own target direction. The first term still turns through the fast angle $`\phi`$. The last one carries twice that angle.

![The ticks at 56 sample sites give the weight as a function of phase error, plotted at right. A tick is a weight. Disk radii require a separate calculation.](figures/array.en.png)

*The ticks at 56 sample sites give the weight as a function of phase error, plotted at right. A tick is a weight. Disk radii require a separate calculation.*

On a very large ring, even a short change in angle usually changes the horizontal coordinate a great deal. The arrows in the first and last terms turn quickly and largely cancel. Near the far left and right of the ring they turn more slowly. The paper counts those contributions too and shows that their average effect near the centre becomes small. The middle term keeps exactly the pattern of turns that we wanted.

There is a serious objection. What if the last term swallows the half unit we just picked out?

[↗ Background 18 · Holography](background.en.md#lesson-18)

<a name="folio-29"></a>

## 8.1　How do we know that half unit survives?

You could object that a rightward arrow can be split in many ways. What is the point of picking out half a unit pointing in the direction I want?

That objection matters. For the disk at the top we have $`\phi=0`$ and $`\theta=\pi/2`$. Our three pieces are

```math
2,\qquad \tfrac12 i,\qquad -\tfrac12 i .
```

The last piece swallows the target whole. We need the other disks in the calculation.

Do the same operation for every disk. **Turn its arrow back by its own target angle.** If each had supplied the ideal $`e^{i\theta}`$, every arrow would now point right. Add the turned arrows and divide by the number of disks. How close is the average to half a unit to the right?

Here are three steps for a calculator or spreadsheet. Use radians, count $`j`$ from 0 to $`N-1`$, and take $`R=N/5`$.

1. Find the position $`\theta_j=2\pi j/N`$ and the angle difference $`u_j=R\cos\theta_j-\theta_j`$.
2. Enter two numbers. The horizontal contribution is $`(2+\cos u_j)\cos u_j`$. The vertical one is $`(2+\cos u_j)\sin u_j`$.
3. Average each column. Repeat after replacing every $`2+\cos u_j`$ by 2.

| Positions | Horizontal, all 2 | Horizontal, cosine | Vertical, cosine |
|---|---|---|---|
| 50 | 0.0000 | 0.5802 | 0.0869 |
| 100 | 0.0000 | 0.5005 | 0.1337 |
| 500 | 0.0000 | 0.4926 | −0.1543 |
| 1,000 | 0.0000 | 0.4806 | −0.1086 |
| 2,000 | 0.0000 | 0.5044 | −0.0184 |
| 10,000 | 0.0000 | 0.4937 | 0.0327 |

Read the last two rows. Five times as many positions and the vertical error actually grew in magnitude. An error can tend to zero while occasionally getting larger along the way.

We have measured how much of the target pattern is hidden in a ring of arrows. To send them to each point near the centre, we still have to account for the differences in path length. First, why does the table have a whole column of zeros?

[↗ Background 20 · Cancellation](background.en.md#lesson-20)

<a name="folio-30"></a>

## 8.2　Pair two disks to explain an exact zero

The table is odd. With every weight set to 2, the horizontal average always reads 0.0000. Did our calculator just run out of digits? For the even numbers of positions used here we can prove that the answer is exactly zero.

Pick a disk and its mirror image across the vertical axis. Think of $`30^\circ`$ in the top right and $`150^\circ`$ in the top left. With an even number of equally spaced positions starting on the right, each has a partner in this mirror. The partner to $`\theta`$ has angle $`\pi-\theta`$, up to a whole turn.

After we undo the target angle for the first disk its angle is $`u=R\cos\theta-\theta`$. What do we get for the second?

```math
u'=R\cos(\pi-\theta)-(\pi-\theta)=-u-\pi .
```

So $`\cos u'=-\cos u`$ and $`\sin u'=\sin u`$. Sketch them. They have opposite horizontal parts and identical vertical parts.

That settles the first question. When both have length 2 the horizontal readings cancel exactly. Now use the cosine prescription. Set $`c=\cos u`$. The two lengths are $`2+c`$ and $`2-c`$. Find the **average** of their horizontal readings.

```math
\frac{(2+c)c+(2-c)(-c)}2=c^2 .
```

Each formerly cancelling pair leaves a nonnegative square after a change of lengths. A disk on the vertical axis has $`c=0`$, so its being its own partner causes no problem. Check the vertical component too. The sines agree and the changes in length are opposite, so the vertical average is unchanged.

For $`N=500`$, the average arrow is about $`(0,-0.1543)`$ without modulation and $`(0.4926,-0.1543)`$ with it. **The horizontal part has grown from zero and the vertical part has stayed put.** We still need the average of the squares to tend to one half and the vertical part to approach zero. Does fast rotation alone guarantee this?

[↗ Background 05 · Fourier modes](background.en.md#lesson-05)

<a name="folio-31"></a>

## 8.3　Do fast turns always cancel?

Try an easy experiment. Start with an arrow pointing right and turn $`90^\circ`$ before drawing the next one. Four arrows add up to zero. Change the step to $`360^\circ`$. We turned faster and all four point right. Speed alone guarantees nothing.

Imagine positions packed like grains of sand into a continuous ring. First cover a little arc near each of the extreme left and right points. We can choose the fraction covered as small as we like. Every arrow has a length limit. Even if the hidden arrows all point right, their total share is small.

On the remaining upper arc the horizontal coordinate decreases. The larger $`R`$ gets, the smaller the **angle** needed for that coordinate to decrease by $`\pi`$. That change reverses the incoming arrow. Another $`\pi`$ turns it back.

Stand at a fixed point $`X`$. From two very close directions the extra distance to you compared with the centre is nearly the same. So the opposite arrows still arrive nearly opposite. Fit many complete turns into a small arc and the leftover bits at the ends count for less and less. The lower arc works the same way. For the term with twice the fast angle, use a horizontal change of $`\pi/2`$ for the reversal.

**Now replace the sand with finitely many disks.** Could we make the $`360^\circ`$ mistake? The distance between adjacent centres is at most the arc length. The change in horizontal coordinate is therefore at most

```math
R\,\frac{2\pi}{N}=\frac{2\pi}{5}.
```

Even twice the fast angle changes by at most $`4\pi/5`$ per step. It cannot skip a whole turn. Near the extreme left and right the steps can still be tiny. That is why we considered those arcs separately.

This is the picture behind the cancellation. Adding up so many “nearly” statements takes an actual bound. [Section 10 of the undergraduate reader](college.en.md) derives one that tends to zero. Our next design question is how to turn the numbers 1, 2 and 3 on paper into settings on a compass.

[↗ Background 20 · Cancellation](background.en.md#lesson-20)

<a name="folio-32"></a>

## 8.4　Holograms also face the problem of recording one real number

Ordinary photographic material can record how bright a spot is. The timing of a wave crest gets lost if we measure intensity alone. Imagine two unit arrows, one pointing right and the other up. Both squared lengths are 1. How could a photograph of those two ones tell us that the arrows pointed in different directions?

One idea in [holographic recording](https://www.nobelprize.org/uploads/2018/06/gabor-lecture.pdf) is to add a known beam, called the reference beam. Let it meet the light from the object on the recording material. Try a single point. The known arrow points right and has length 1.

| Object arrow | Squared length | Add the reference | New squared length |
|---|---|---|---|
| Right | 1 | Two right | 4 |
| Up | 1 | One right, one up | 2 |
| Left | 1 | Cancellation | 0 |

Brightness now carries information about direction. If the angle between the arrows is $`\delta`$, use Pythagoras to calculate the squared length of their sum.

```math
(1+\cos\delta)^2+\sin^2\delta
 =2+2\cos\delta .
```

Notice the cosine! It appears when we combine the waves. Physicists call this the interference term. A brightness of 2 still cannot distinguish up from down. One real number has no magic power to remember everything. We need to look at a whole pattern and use the known reference direction to separate waves.

Now look at our order $`2+\cos(\theta-\phi)`$. It uses the same angle difference with half the variation in brightness, so even the darkest position gets a positive weight. We know both the desired wave and the illuminating wave. We can **compute the pattern directly** and use it to choose disk sizes. This analogy explains why the formula is worth trying. The three terms in Section 8 and the error estimates explain why it works for sound.

Let us turn one number in that pattern into a radius.

[↗ Background 18 · Holography](background.en.md#lesson-18)

<a name="folio-33"></a>

## 9　Take away every disk except one

You have a compass ready and want a radius. I need to know something first. If we halve the radius, will the wave sent back by this disk be half as strong?

Put the origin at the disk centre. Choose units so a wave makes one complete turn in a distance $`2\pi`$. Start with an incoming arrow of length 1 pointing right at the centre. Call the radius $`\rho`$. Around the rim, the incoming phase varies by at most $`2\rho`$. On a tiny disk almost every point receives the same arrow.

First look at the **average** around the rim. If the incoming average is 1, the sound-soft condition says that the disk has to send back about $`-1`$ at its own surface. This is puzzling. However small the disk gets, it still has to cancel nearly a full unit there. Why would a smaller disk give a weaker echo far away?

Next we need a yardstick for outgoing waves. Imagine a point at the centre sending waves out in every direction. Call the standard circular wave at distance $`r`$ by its mathematical name, the order-zero Hankel function $`H_0(r)`$. For now we only need to know how to use it. Multiply this standard wave by $`b_0`$. Its reading on the rim becomes $`b_0H_0(\rho)`$. The multiplier includes a turn as well as a change in length.

```math
1+b_0 H_0(\rho)\approx0,\qquad
 b_0\approx-\frac{1}{H_0(\rho)}.
```

**On a smaller disk the rim lies closer to the imaginary point source.** The standard wave gets very large there. To make $`-1`$ at the rim, we need only a tiny fraction of the standard wave. At a fixed distant receiver we also get just that small fraction.

The 1 in this calculation was approximate. Average the incoming plane wave exactly around the rim and the result has a name, $`J_0(\rho)`$. The exact coefficient for the average mode of an isolated disk is therefore $`-J_0(\rho)/H_0(\rho)`$. The point source is a mathematical yardstick. We put no sound source inside the real disk.

[↗ Background 08 · Layers](background.en.md#lesson-08)

<a name="folio-34"></a>

## 9.1　A million times smaller and only half the response?

One number is missing. How large is $`H_0(\rho)`$ extremely close to its centre?

Think about the geometry. Circles of radius $`r`$ and $`2r`$ have circumferences in the ratio one to two. If the same amount of something passes uniformly through each circle, the amount per unit length on the outer circle is half as large.

Close to the centre the dominant part of the standard circular wave follows a related rule. Its **rate of change** is roughly proportional to $`1/r`$. Shrink the radius from $`10^{-5}`$ to $`10^{-6}`$, then to $`10^{-7}`$. The second trip covers a tenth of the distance but the rate of change is about ten times larger. Each factor of ten gives roughly the same change in the small-radius regime.

What counts factors of ten? A logarithm. For example $`\log_{10}10^6=6`$. Our formula uses the natural logarithm $`\log`$, with base $`e\approx2.71828`$, often labelled ln on a calculator. Changing the base just changes a constant.

Compare this intuition with the [formula for a standard circular wave](https://dlmf.nist.gov/10.8.E2). Keep the dominant term when $`\rho`$ is very small.

```math
H_0(\rho)\approx-\frac{2i}{\pi}\log(1/\rho).
```

Take the length of the arrow, remembering that $`i`$ has length 1. Take the reciprocal as in the previous section.

```math
|b_0|\approx\frac{1}{|H_0(\rho)|}
 \approx\frac{\pi}{2\log(1/\rho)} .
```

Try $`10^{-6}`$ and $`10^{-12}`$. The logarithms are $`6\log10`$ and $`12\log10`$. The radius shrank by a factor of a million and the leading response only halved. To double the response, try taking the square root of the radius.

Notice the directions too. A nearly downward $`H_0(\rho)`$ multiplied by a nearly downward $`b_0`$ turns through $`-90^\circ`$ twice to give the leftward $`-1`$. This accounts for part of the common turn we set aside in Section 7.

[↗ Background 19 · Logarithms](background.en.md#lesson-19)

<a name="folio-35"></a>

## 9.2　Start at the receiver and work backwards

Two lengths are easy to confuse. The strength of one disk depends on its radius $`\rho`$. How far its wave travels depends on the radius $`R`$ of the ring. Think of the size of a sesame seed and the distance from that seed to you.

**How much is lost on the way?** Picture circular ripples in a pond. In our two-dimensional model the same energy spreads over a distant circumference $`2\pi R`$. Energy per unit length is proportional to $`1/R`$. Energy goes as amplitude squared, so amplitude goes as $`1/\sqrt R`$.

Move a distant ring from radius 100 to radius 400. Four times the travel leaves half the amplitude. To deliver as much as before we need twice the response from the disk. That is where the factor $`\sqrt R`$ enters.

**How many disks share the job?** We wanted an **average** over directions in Section 6. Each of $`N`$ arrows gets a share $`1/N`$. In Section 7 we also wanted to adjust each share by $`h_j`$. Finally we can scale up the whole average by $`M`$ to dominate the original wave that reaches the centre directly. Set aside constants common to every disk. The calculation for disk $`j`$ reads

```math
\underbrace{\frac{M h_j}{N}}_{\text{at centre}}
 \times\underbrace{\sqrt R}_{\text{undo spreading}}
 =\underbrace{\frac{M\sqrt R}{N}h_j}_{\text{at disk}} .
```

Take $`N=2000`$, $`R=400`$ and $`M=5`$. If this disk has weight 2, its share at the centre is $`5\times2/2000=0.005`$. Multiply back by $`\sqrt{400}=20`$ to get a response of $`0.1`$. Divide $`0.1`$ by 20 again to check that the multiplication went the right way.

These shares describe lengths **before the arrows are added**. Some arrows reinforce one another and some cancel. At the exact centre the target wave is zero. Adding all the lengths would give a completely wrong prediction there.

[↗ Background 19 · Logarithms](background.en.md#lesson-19)

<a name="folio-36"></a>

## 9.3　Give the compass its setting

On the left is the response of a disk. On the right is its assignment from Section 9.2. Set them equal. Clear the denominators, then leave $`\log(1/\rho)`$ on its own.

```math
\begin{aligned}
 \frac{\pi}{2\log(1/\rho)}&=\frac{M\sqrt R}{N}h,\\
 \pi N&=2M\sqrt R\,h\log(1/\rho),\\
 \log(1/\rho)&=\frac{\pi N}{2M\sqrt R\,h},\\
 \rho&=\exp\left(-\frac{\pi N}{2M\sqrt R\,h}\right).
 \end{aligned}
```

For the last step, if $`\log(1/\rho)=t`$, then $`1/\rho=e^t`$. The minus sign comes from taking the reciprocal. Continue with a response of 0.1. Then $`t=\pi/(2\times0.1)=5\pi`$. Enter $`e^{-5\pi}`$ and you should get about $`0.000000151`$.

![Equal increments in weight require very different changes in radius. Adjacent ticks differ by a factor of 100. Radii are dimensionless.](figures/gain.en.png)

*Equal increments in weight require very different changes in radius. Adjacent ticks differ by a factor of 100. Radii are dimensionless.*

| Weight | Radius, approx. | Target | Single disk, approx. |
|---|---|---|---|
| 1 | $`2.27\times10^{-14}`$ | 0.05 | 0.04975 |
| 2 | $`1.51\times10^{-7}`$ | 0.10 | 0.09878 |
| 3 | $`2.83\times10^{-5}`$ | 0.15 | 0.14675 |

The last column is calculated for the mean mode of one isolated disk. You can see the difference from the target. In the real experiment the disks hear each other too. We have no proof that this particular choice of 2,000 disks would suffice.

[↗ Background 19 · Logarithms](background.en.md#lesson-19)

<a name="folio-37"></a>

## 10　Does the calculation survive a whole chorus of disks?

A class clapping to a beat would be easy to time if every pupil listened only to the teacher. What if each pupil also responded to every neighbour's clap? Some sounds would reinforce each other, others would cancel. Our disks have this problem too.

For a quick estimate we might add up the lengths of all the arriving arrows as if they pointed the same way. That gives an upper bound growing roughly like $`\sqrt N`$. Each disk's main response shrinks roughly like $`1/\sqrt N`$. Multiply and we get a constant scale. This estimate gives us no way of knowing whether adding disks helps.

The proof keeps the directions. The centres lie on a circle. Two positions five steps apart are the same distance apart wherever we start. We can use this to test one ripple around the ring at a time. Even for the worst one, the transfer between disks grows at most on the scale $`N^{1/3}`$. Now multiply.

```math
N^{1/3}\,\frac1{\sqrt N}=\frac1{N^{1/6}} .
```

This becomes small eventually. To halve that last factor, we have to multiply the number of disks by $`2^6=64`$. There is a lot of room between “finitely many will do” and “a few will do”. We have also left out constants that depend on the chosen $`M`$.

![Follow the plane wave from the left and the feedback from the right. The array receives the central outgoing wave as well as the plane wave. Arrows show dependencies, with only part of the array drawn.](figures/roundtrip.en.png)

*Follow the plane wave from the left and the feedback from the right. The array receives the central outgoing wave as well as the plane wave. Arrows show dependencies, with only part of the array drawn.*

Once we have accounted for the disks, the centre sends waves back to them. Move the inner wall and the wave it sends changes. The disks then return a different wave. Won't our carefully adjusted pencil line have to move all over again?

[↗ Background 23 · Feedback](background.en.md#lesson-23)

<a name="folio-38"></a>

## 10.1　How does feedback enter the experiment?

Point a microphone at a loudspeaker. You may hear a piercing squeal. The loudspeaker plays what the microphone picks up. The microphone picks it up again. A signal makes a trip and influences its own future output. This is **feedback**. It can grow or it can settle quickly.

Our disks contain no microphones. Their boundaries have to stay quiet, so they must cancel waves from other disks as well. This requirement alone creates feedback.

Try a toy problem with two disks. Hearing just the original wave, A would send out 1 and B would send out 2. Together, A sends out an extra quarter of B’s signal and B an extra quarter of A’s. Call the final outputs $`x,y`$.

```math
x=1+y/4,\qquad y=2+x/4 .
```

Substitute the second equation into the first. This gives $`x=1.5+x/16`$, hence $`x=1.6`$ and $`y=2.4`$. How many echoes have we included?

Replace the $`x`$ on the right of $`x=1.5+x/16`$ by the same expression. Keep going and you see

```math
x=1.5\left(1+\frac1{16}+\frac1{16^2}+\cdots\right)=1.6 .
```

A to B and back to A costs two factors of one quarter. Solving the simultaneous equations has already included arbitrarily many trips.

Now change the transfer factor to 1. We get $`x=1+y`$ and $`y=2+x`$, so $`x=3+x`$. These toy equations have no solution. Before counting every echo we need a reason to believe the equations are solvable.

Each real path also turns the arrow. Section 10 estimates the largest possible gain for any input after a transfer between disks and the response of the receiving disks. Bring it below 1 and we can add all the trips as we did here. Once we have dealt with feedback within the ring, there is still the feedback between the ring and the central object.

[↗ Background 23 · Feedback](background.en.md#lesson-23)

<a name="folio-39"></a>

## 10.2　Which part of the ring is hardest to quiet?

To make a long resultant arrow, try to make the arrows point the same way on arrival. Your job now is to cause trouble. Suppose all the disks are sending waves towards the rightmost disk. You can turn the starting arrow back by the same increment at every step around the ring. Which increment will make many arrivals line up?

Join two disks to the centre of the array to make an isosceles triangle. For disks $`l`$ steps apart the angle is $`2\pi l/N`$. Drop a perpendicular from the centre. Half the base is $`R\sin(\pi l/N)`$. Hence

```math
\text{chord}=2R\sin(\pi l/N),\qquad
 \text{arc}=2R\pi l/N=2\pi l/5 .
```

For direct propagation we need the chord. But we have a simple way to remove the turn due to the **arc**. Turn back $`2\pi/5`$ at each step. For 1,000 disks we turn back 200 full turns, returning to the start consistently. Considering just the travel phase, that leaves the gap between arc and chord.

| Steps | Remaining phase gap in radians | In degrees |
|---|---|---|
| 10 | 0.0021 | about 0.1° |
| 50 | 0.2581 | about 15° |
| 75 | 0.8696 | about 50° |
| 100 | 2.0569 | about 118° |

Remember the sine series in Section 6.3. The first term of $`u-\sin u`$ is $`u^3/6`$. So the gap starts with $`(\pi^3/15)l^3/N^2`$. Multiply the disk count by 8. We can take 4 times as many steps and keep the leading gap the same, since $`4^3=8^2`$.

The number of disks that stay roughly aligned is on the scale $`N^{2/3}`$. The length arriving from each falls roughly like the reciprocal square root of its step count. The sum of the first $`K`$ such lengths grows like $`\sqrt K`$. Insert $`K=N^{2/3}`$ to see $`N^{1/3}`$.

We tried one troublesome input and found a stretch where cancellation is hard. **How do we bound every troublesome input?** [Sections 8.3 through 9.1 of the proof guide](proof.en.md) count the more distant disks in blocks as well.

[↗ Background 20 · Cancellation](background.en.md#lesson-20)

<a name="folio-40"></a>

## 11　When are we allowed to say it matches exactly?

Pick a number $`x`$, send it through the rule $`1+x/4`$, and ask to get the same number back. Try zero first and use each answer as the next input.

```math
0,\quad 1,\quad 1.25,\quad 1.3125,\quad 1.328125,\quad\ldots
```

Each step travels a quarter of the previous distance. If the next step covers $`d`$, all the remaining steps together cover $`d+d/4+d/16+\cdots=4d/3`$. The numbers settle down to a definite limit. Put it through the rule and out it comes unchanged. Solving $`x=1+x/4`$ gives $`4/3`$. It is an **exact solution** even though none of the finite decimals above equals it.

Now replace the number by a whole shape. Given a trial shape at the centre, first calculate the wave including all the trips back and forth. Then use Sections 4 and 5 to find the shape we should have in that background. We have a rule that takes a shape and returns a shape.

Why should this settle down? Waves from the centre weaken on the way to the distant disks. The proof shows that the **change** due to a small difference in shapes also weakens on the round trip. If the disks are far enough away, the two returned shapes are at most half as far apart as the originals. The rule keeps us inside the allowed range. Just as before, we can bound the sum of all the remaining changes. The space of shapes contains the limit and the rule is continuous. The final shape agrees exactly with the one returned.

The order matters. First choose $`M`$ large enough to make the reference pattern stand out near the centre. Then choose a sufficiently large **finite integer** $`N`$ and fix every disk. What goes to a limit after this is the sequence of trial shapes. There are only finitely many objects in the experiment, and nothing moves during it.

Back in Section 1 we finally have the dashed line. Fill the space up to it. The old wave remains a solution everywhere that is left. One incoming wave, two different obstacles, identical recordings in every direction.

[↗ Background 15 · Implicit maps](background.en.md#lesson-15)

<a name="folio-41"></a>

## 11.1　Did we secretly turn up the source?

Section 9 said we wanted to scale up part of the sound by $`M`$. Did we follow the rule of one fixed incoming wave?

Suppose you are trying to recognise the arrow $`(3,4)`$, but $`(1,0)`$ keeps getting added to it. The sum is $`(4,4)`$, which points the wrong way. Now make the first arrow $`(300,400)`$. The sum is $`(301,400)`$. To compare shapes, divide both readings by 100. You see $`(3.01,4)`$. The unwanted part has a hundredth of its previous size on this scale.

We do the same with waves. The plane wave $`p`$ reaching the centre directly stays at its original strength. The extra contribution comes from the disks we design. Write the main target component that comes back as $`\lambda v_0`$. The nonzero complex number $`\lambda`$ grows in magnitude with $`M`$. Its angle includes the common turn on the trip back from the ring.

On paper we calculate

```math
\frac{p+\lambda v_0+\text{error}}{\lambda}
 = v_0+\frac{p}{\lambda}+\frac{\text{error}}{\lambda}.
```

Dividing by $`\lambda`$ turns every arrow back through the same angle and rescales every length by the same factor. A zero arrow remains zero in the new units. The reverse holds too.

First make $`|\lambda|`$ large enough for $`p/\lambda`$ to use only part of the error allowance. Then take sufficiently many disks to fit the remaining error inside the allowance. Now the two-wall argument can work. Having obtained two exact zero curves, multiply back by $`\lambda`$. **What is the coefficient of the original $`p`$ now?** It is 1.

The disks redirect waves. We ask for the approximation only in a region of fixed size near the centre, leaving plenty of space elsewhere for other waves to travel. Far away the rule is still the prescribed incoming wave plus outward scattering.

[↗ Background 24 · Quantifiers](background.en.md#lesson-24)

<a name="folio-42"></a>

## 12　How did a search for impossibility lead us here?

Suppose someone had first asked you to prove that careful listening always distinguishes different objects. Where would you start?

One method is proof by contradiction. Assume two different objects give identical readings. Look for something that must then happen, but that you know is impossible. Take a small object sitting inside a larger one. Equal far fields force the same wave outside both. The wall of the large object becomes a whole zero curve in the air in the experiment with the small one. **So try to prove that no such extra curve can exist.**

Someone brings you $`J_1(r)e^{i\theta}`$. You know the objection immediately. It uses the wrong incoming wave. But pause. This picture has two circles shared by both snapshots. It even tells you the slopes near each circle. Throw out the picture and you lose all that too.

Try changing one word in the question. Replace “Can we use this wave **directly** in the experiment?” with “Can we produce this wave **approximately** in a small central region?”

Two new problems appear. An approximation can lose both zero curves, so we need to know whether the walls can change with the wave. The source is fixed, so we need to know how a ring of passive disks can redistribute the existing wave. Sections 3 through 5 tackle the first question. Sections 6 through 10 tackle the second. Section 11 makes both answers work in the same apparatus.

Look back at the apparently inadmissible picture. It could never settle the question on its own. It told us **what to approximate, which two things to adjust, and where to check whether they really worked**.

Mathematically, one such pair disproves the claim that every two different objects can be told apart. A question requiring the object itself to be connected has different rules. The moment we place the separate disks we leave those rules behind.

[↗ Background 22 · Observability](background.en.md#lesson-22)

<a name="folio-43"></a>

## 13　Try being the referee

**Remove the disks.** The wave changes. Our reason for the pencil line to stay quiet disappears. This construction leaves the question for a single connected obstacle open.

**Give every microphone a million extra digits.** They still cannot tell this pair apart. The waves agree at every common exterior point. Changing the incident direction would be a different experiment. The guarantee concerns the one wave we specified.

**Replace “many” by “infinitely many”.** Someone says the target wave is an average over all directions, so we must need infinitely many disks. Ask them which number really needs to be exact in Section 3. We use the target wave to choose a nearby background. It is the zeros on the two curves that need to be exact. For a fixed number of disks the wall adjustments and conservation in Sections 4, 5 and 11 achieve that.

**Listen only for strength, ignoring timing.** Our two records agree even in timing, so throwing that information away still leaves a tie. Conversely, demonstrating equal strength alone would fall short. The arrows $`(3,4)`$ and $`(-4,3)`$ in Section 1.2 both have length 5. At time zero their readings differ by 7.

**Superimpose the two experiments.** Call the small disks collectively $`B`$. The first trial uses $`B`$ and the small object $`H`$. The second uses $`B`$ and the large object $`O`$. The small object lies strictly inside the large one, but every common disk has exactly the same rim. The second configuration occupies more space and still shares some of the first boundary. Air can move between the disks to the centre. The objects are separate and the air outside them is connected.

**Tell the story from the first picture.** Why does the vertical line fail? Why let both walls move? How did half a unit emerge from disks that could mainly change lengths? The part that is hardest to retell is a good place to open the [undergraduate reader](college.en.md).

[↗ Background 24 · Quantifiers](background.en.md#lesson-24)
