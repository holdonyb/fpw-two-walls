# Pause at each figure and predict the next step

[中文](README.zh.md) · [Contents](../README.md) · [Download the offline lab](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/lab.html)

Write down a prediction, then open the explanation below the plot. In the first pair, take three points on the same diameter. Compare colors at each point a quarter of a period apart. Which two radii give the same reading at every angle?

All readings come from formulas or numerical models. Geometry sketches are schematic. The wall correction uses truncated cylindrical waves and separate fitting and test points. The examples do not certify dimensions for a physical array.

[Plotting code](../../tools/plates.py) · [Data and checksums](plate-data.json) · [Worked examples](../../tools/worked_examples.py) · [Rebuilding](../../tools/README.md)

## 01　Which line disappears a quarter of a period later?

![Two readings of the same reference wave a quarter cycle apart, on one scale. The dashed diameters move. Both solid circles stay at zero.](quadrature.en.png)

<details>
<summary>How to read the figure</summary>

Two readings of the same reference wave a quarter cycle apart, on one scale. The dashed diameters move. Both solid circles stay at zero.

</details>

[PDF](quadrature.en.pdf) · [PNG](quadrature.en.png) · [High school](../school.en.md) · [Guide](../proof.en.md)

## 02　Which measurements at X survive the change?

![Only the central filling changes. The fields agree at X and everywhere else in the common exterior. The gold disks are schematic in number, radius and spacing.](samefield.en.png)

<details>
<summary>How to read the figure</summary>

Only the central filling changes. The fields agree at X and everywhere else in the common exterior. The gold disks are schematic in number, radius and spacing.

</details>

[PDF](samefield.en.pdf) · [PNG](samefield.en.png) · [High school](../school.en.md) · [Undergraduate](../college.en.md) · [Guide](../proof.en.md)

## 03　Why can a near miss fail to reach zero?

![The axes record two readings at a point. The open circle is the target. A horizontal adjustment can miss it for every setting.](miss.en.png)

<details>
<summary>How to read the figure</summary>

The axes record two readings at a point. The open circle is the target. A horizontal adjustment can miss it for every setting.

</details>

[PDF](miss.en.pdf) · [PNG](miss.en.png) · [High school](../school.en.md) · [Guide](../proof.en.md)

## 04　What happens to a two-ripple deformation when it multiplies a rotating wave?

![The ripple is exaggerated. At right each harmonic has unit amplitude over one turn, with its real and imaginary parts shown separately. The last column gives the transfer magnitudes.](split.en.png)

<details>
<summary>How to read the figure</summary>

The ripple is exaggerated. At right each harmonic has unit amplitude over one turn, with its real and imaginary parts shown separately. The last column gives the transfer magnitudes.

</details>

[PDF](split.en.pdf) · [PNG](split.en.png) · [High school](../school.en.md) · [Undergraduate](../college.en.md) · [Guide](../proof.en.md)

## 05　Does halving the perturbation halve the corrected error?

![Radial displacements per unit perturbation at left. At right the perturbation doubles at each step. A 37-mode outgoing solve is sampled at 3,072 angles. Both plot axes are logarithmic.](correction.en.png)

<details>
<summary>How to read the figure</summary>

Radial displacements per unit perturbation at left. At right the perturbation doubles at each step. A 37-mode outgoing solve is sampled at 3,072 angles. Both plot axes are logarithmic.

</details>

[PDF](correction.en.pdf) · [PNG](correction.en.png) · [Undergraduate](../college.en.md)

## 06　What happens when you undo the decay of high frequencies?

![The same gap before and after weighting, on different logarithmic vertical scales. The first 100 modes are computed. The dashed line is the analytic limit.](ratios.en.png)

<details>
<summary>How to read the figure</summary>

The same gap before and after weighting, on different logarithmic vertical scales. The first 100 modes are computed. The dashed line is the analytic limit.

</details>

[PDF](ratios.en.pdf) · [PNG](ratios.en.png) · [Undergraduate](../college.en.md) · [Guide](../proof.en.md)

## 07　Can taking more terms repair a small shortfall in exponential width?

![Left, the available width peaks on the test wall. Right, on a logarithmic vertical scale, losing 0.01 in width costs a factor of nearly 3,000 at mode 800.](band.en.png)

<details>
<summary>How to read the figure</summary>

Left, the available width peaks on the test wall. Right, on a logarithmic vertical scale, losing 0.01 in width costs a factor of nearly 3,000 at mode 800.

</details>

[PDF](band.en.pdf) · [PNG](band.en.png) · [Undergraduate](../college.en.md) · [Guide](../proof.en.md)

## 08　How does a flux balance fix the last number?

![One example of cancellation and one hypothetical residual with the reference derivative. The proof only needs a nonzero coefficient in the total flux.](balance.en.png)

<details>
<summary>How to read the figure</summary>

One example of cancellation and one hypothetical residual with the reference derivative. The proof only needs a nonzero coefficient in the total flux.

</details>

[PDF](balance.en.pdf) · [PNG](balance.en.png) · [High school](../school.en.md) · [Undergraduate](../college.en.md) · [Guide](../proof.en.md)

## 09　Eight waves already give a dark ring. Is it silent?

![Magnitude of the equally spaced angular average on one scale. Dashed circles mark the first two theoretical roots. The counts refer to quadrature directions only.](design.en.png)

<details>
<summary>How to read the figure</summary>

Magnitude of the equally spaced angular average on one scale. Dashed circles mark the first two theoretical roots. The counts refer to quadrature directions only.

</details>

[PDF](design.en.pdf) · [PNG](design.en.png) · [High school](../school.en.md) · [Undergraduate](../college.en.md) · [Guide](../proof.en.md)

## 10　How can lengths alone make the average point right?

![In coordinates relative to each target, the vertical contributions still cancel. The horizontal ones now leave 2. This is arithmetic with four phases.](arrows.en.png)

<details>
<summary>How to read the figure</summary>

In coordinates relative to each target, the vertical contributions still cancel. The horizontal ones now leave 2. This is arithmetic with four phases.

</details>

[PDF](arrows.en.pdf) · [PNG](arrows.en.png) · [High school](../school.en.md)

## 11　Which quantity sets the location of a disk and which sets its size?

![The ticks at 56 sample sites give the weight as a function of phase error, plotted at right. A tick is a weight. Disk radii require a separate calculation.](array.en.png)

<details>
<summary>How to read the figure</summary>

The ticks at 56 sample sites give the weight as a function of phase error, plotted at right. A tick is a weight. Disk radii require a separate calculation.

</details>

[PDF](array.en.pdf) · [PNG](array.en.png) · [High school](../school.en.md) · [Undergraduate](../college.en.md) · [Guide](../proof.en.md)

## 12　By what factor must we change the radius to double the echo?

![Equal increments in weight require very different changes in radius. Adjacent ticks differ by a factor of 100. Radii are dimensionless.](gain.en.png)

<details>
<summary>How to read the figure</summary>

Equal increments in weight require very different changes in radius. Adjacent ticks differ by a factor of 100. Radii are dimensionless.

</details>

[PDF](gain.en.pdf) · [PNG](gain.en.png) · [High school](../school.en.md)

## 13　What disappears if you take absolute values first?

![For 64 to 65,536 disks, the absolute row sum and spectral norm are both divided by the square root of N. The power bound comes from a separate oscillatory-sum proof.](ring.en.png)

<details>
<summary>How to read the figure</summary>

For 64 to 65,536 disks, the absolute row sum and spectral norm are both divided by the square root of N. The power bound comes from a separate oscillatory-sum proof.

</details>

[PDF](ring.en.pdf) · [PNG](ring.en.png) · [Undergraduate](../college.en.md) · [Guide](../proof.en.md)

## 14　Which leg of the return trip makes the feedback small?

![Follow the plane wave from the left and the feedback from the right. The array receives the central outgoing wave as well as the plane wave. Arrows show dependencies, with only part of the array drawn.](roundtrip.en.png)

<details>
<summary>How to read the figure</summary>

Follow the plane wave from the left and the feedback from the right. The array receives the central outgoing wave as well as the plane wave. Arrows show dependencies, with only part of the array drawn.

</details>

[PDF](roundtrip.en.pdf) · [PNG](roundtrip.en.png) · [High school](../school.en.md) · [Undergraduate](../college.en.md) · [Guide](../proof.en.md)
