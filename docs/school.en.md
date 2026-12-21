# Can one wave reveal the shape inside?

[中文](school.zh.md) · [PDF](school.en.pdf) · [TeX](tex/school.en.tex) · [Index / 目录](README.md)

Imagine placing a few objects in a large pool. A row of straight, equally spaced wave crests comes from the left. A ring of extremely precise instruments far away measures how strong the waves are in every direction and when the crests arrive. If every instrument gives the same reading in two experiments, must the objects be the same?

In the two-dimensional mathematical model studied here, **the objects can be different**. Even perfect instruments may fail to distinguish them. A sine wave explains the key step. The hard part is arranging for that step to work. The pool is an analogy. The theorem concerns an ideal two-dimensional acoustic wave equation.

## 1  Zero at all times is a strong requirement

Consider a vibrating string described by

```math
y(x,t)=\sin x\cos t .
```

At $`t=\pi/2`$ the entire string happens to pass through its middle line. Two positions, $`x=\pi`$ and $`x=2\pi`$, have a special property. Their displacement is zero whenever we look. Such points are called nodes.

Suppose you watch only the part to the right of $`2\pi`$. If you pin the string at $`2\pi`$, the old vibration still meets the condition on the right. That point was already motionless. This is a demonstration of one idea. The actual problem also prescribes the incoming wave and the behavior of the outgoing wave on an infinite plane.

## 2  In two dimensions we need a closed curve of zeros

Write a vibration at a position as $`A(x)\cos t+B(x)\sin t`$. Look at $`t=0`$ and $`t=\pi/2`$. For the vibration to stay at zero, both $`A(x)`$ and $`B(x)`$ must vanish. Conversely, if they both vanish, the vibration is always zero. We often package the two numbers into a complex number. Asking for that number to vanish checks both conditions at once.

A sound-soft object requires the total acoustic pressure on its boundary to stay at zero. Call the small central object $`H`$. From here on, use $`B`$ for a group of small disks around it. Suppose a second smooth closed curve surrounds $`H`$ and the total pressure stays zero everywhere on that curve as well. Call the region it encloses $`O`$.

![The same array of dark disks surrounds two different central domains. The dashed curve is a second nodal curve in A. The shapes, disk count, radii and spacing are schematic.](figures/geometry.en.png)

*The same array of dark disks surrounds two different central domains. The dashed curve is a second nodal curve in A. The shapes, disk count, radii and spacing are schematic.*

Now do the second experiment. Keep every peripheral disk in place. Enlarge the central object from $`H`$ to $`O`$. Use the wave from the first experiment throughout the remaining region. Check the requirements one by one.

**The incoming wave is the same.** The same crests come from the left in both experiments.

**All boundary conditions hold.** The small disks are unchanged. The new central boundary was a curve of zeros in the first experiment.

**The remaining region still works.** The wave there obeys the same equation. The scattered wave travels outward far away. Enlarging the center added nothing at infinity.

For fixed objects and a fixed incoming wave, this model has only one physical solution. The wave from the first experiment meets every condition in the region left by the second experiment. It must therefore be the second solution as well. The waves agree at every point of the common exterior, so their distant readings agree too. This is the short logical core of the counterexample.

## 3  Where can a second curve come from?

There is a useful circular wave whose radial factor looks like the graph below. The symbol for it is $`J_1(r)`$, where $`r`$ is the distance from the center. You only need to see where it crosses the horizontal axis.

![The first two positive zeros of the Bessel function of the first kind of order one bound the reference shell. This graph shows the radial factor of the local reference mode.](figures/radial.en.png)

*The first two positive zeros of the Bessel function of the first kind of order one bound the reference shell. This graph shows the radial factor of the local reference mode.*

Multiply that radial factor by $`\cos\theta+i\sin\theta`$, where $`\theta`$ is the angle around the center. The angular factor never vanishes. When $`r`$ equals either $`a`$ or $`b`$ in the graph, the product is zero at every angle. That gives two circles.

The catch is the incoming wave. The problem permits only a plane wave. Sending in the circular wave from this graph would change the experiment. The proof has to get the required effect near the center using the prescribed plane wave.

## 4  How the disks help, and how the error disappears

**Find what can be adjusted.** The proof shows that if the wave near the center is close enough to the reference wave, the two circular boundaries can be reshaped slightly so that the total pressure vanishes exactly on both closed curves. They need no longer be circles. There are infinitely many points on each curve, which makes this much harder than adjusting the pressure at a finite list of sensors.

**Arrange physical objects.** Place many tiny sound-soft disks far away. Each disk scatters the same incoming plane wave. With suitable locations and radii, their returning waves add up near the center to approximate the effect of the reference wave. The disks are present in both experiments. There are no hidden loudspeakers.

**Account for the round trips.** Changing the center changes what reaches the disks. The disks then change what reaches the center. The proof gives an adjustment rule that shrinks each difference by at least a factor of two. If the first difference has size $`1`$, the next differences are at most

```math
\tfrac12,\quad\tfrac14,\quad\tfrac18,\quad\ldots
```

The tail of this series becomes arbitrarily small. Completeness of the space of adjustments and continuity of the rule give a shape that the rule leaves unchanged. Such a shape is called a fixed point. It is what takes us from a close approximation to exact zeros on both boundaries.

There are two different processes here. First select enough disks, then keep that finite number fixed. The repeated adjustments happen to candidate shapes in the mathematics. Each final experiment contains only finitely many objects.

## 5  Try three questions

**Question one.** If a million sampled points on the dashed curve all read zero, does this prove zero pressure everywhere on the curve?

There are still gaps between the samples. The paper proves that the entire boundary function vanishes.

**Question two.** If we record only the strength of the waves and ignore the arrival time of their crests, could we distinguish this pair?

No. The more complete complex readings already agree, so their magnitudes agree too.

**Question three.** Can we take away all the small disks and keep only one connected object?

The proof gives no such conclusion. The disks help produce the local wave. Removing them changes the first solution and removes our guarantee of the second nodal curve.

**One idea to remember.** A closed curve on which the pressure is always zero can become a new boundary. The challenge is to produce it exactly with the prescribed incoming wave and finitely many real objects.
