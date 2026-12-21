# What one incident plane wave determines

[中文](results.zh.md) · [PDF](results.en.pdf) · [TeX](tex/results.en.tex) · [Index / 目录](README.md)

**Result.** Even an exact complex far-field pattern in every observation direction does not guarantee uniqueness in the class of finite, possibly disconnected, sound-soft obstacles considered here. This holds for every prescribed positive wavenumber and unit incident direction. The proof is existential. It supplies no dimensioned manufacturing plan.

## 1  Order of quantifiers

Work in a fixed coordinate system in the plane. Each obstacle is a finite union of bounded open Jordan domains. The component closures within an obstacle are pairwise disjoint and every boundary is regular and real analytic. The physical exterior is the complement of the closed obstacle. The total field is the incident field plus a scattered field obeying the Sommerfeld radiation condition. It solves the Helmholtz equation and vanishes on every boundary. The observation is a complex function of angle, including both amplitude and phase.

For every $`k>0`$ and $`d\in S^1`$, there exist a nonempty finite array $`B`$ of passive disks and central domains $`H,O`$ such that $`\overline H\subset O`$ and $`\overline B\cap\overline O=\varnothing`$. Set

```math
D_-=B\sqcup H,\qquad D_+=B\sqcup O .
```

There is one scattered-field function $`s`$ and one far-field function $`F`$ such that $`e^{ikd\cdot x}+s`$ solves each sound-soft problem on its own exterior. Only the appropriate restrictions of the functions matter. In particular,

```math
D_-\subsetneq D_+,\quad \overline{D_-}\subsetneq\overline{D_+},\qquad
  F_{D_-}(\omega;d,k)=F_{D_+}(\omega;d,k)\quad(\omega\in S^1).
```

The central shell has positive area, so the obstacles have different areas. The shared disk boundaries imply $`\overline{D_-}\not\subseteq D_+`$. Both exteriors are connected. The obstacles are chosen after fixing $`k,d`$. The theorem does not switch the quantifiers to give one pair working for every incident wave.

![The same array of dark disks surrounds two different central domains. The dashed curve is a second nodal curve in A. The shapes, disk count, radii and spacing are schematic.](figures/geometry.en.png)

*The same array of dark disks surrounds two different central domains. The dashed curve is a second nodal curve in A. The shapes, disk count, radii and spacing are schematic.*

## 2  Why the witness suffices

In the exterior of the smaller obstacle the construction solves exactly for a second smooth closed curve $`\partial O`$ on which $`U=0`$. Fill the center up to that curve. The restricted field still satisfies the equation, the zero boundary condition and the radiation condition. Uniqueness for the exterior Dirichlet problem identifies it with the physical field of the larger obstacle. Far-field equality follows from equality of fields. No numerical tolerance enters the inference.

Let $`Y`$ denote the outer normal derivative traces of shell Dirichlet eigenfunctions and let $`Q_d`$ denote the normal derivative of the larger obstacle's total field on $`\partial O`$. The smaller obstacle's field in the shell witnesses $`Q_d\in Y`$. This refutes a proposed universal exclusion of such matching. A separate transport question involving crossings between different boundaries is untouched by this example.

## 3  Evidence by result

**Main theorem.** PI525 supplies a mathematical argument. The public Lean project formalizes a real-coordinate counterexample, the single-valued forward data and failure of injectivity. The separate specification imports only Mathlib. A matching proof supplies the witnesses from the library. No external peer review is claimed.

**Mathematical supplement.** PI526 studies a sparser equal-radius array, nonresonance of each filled component, a double eigenvalue of the shell, the kernel on incident measures and well-separated replication. These refinements have their own proofs and hypotheses and are outside the main Lean verification. For each $`q\ge1`$ replication gives a data set with at least $`2^q`$ candidates. The data may vary with $`q`$. No exact two-solution classification is asserted here.

**Companion results.** PI519–524 include bounds on the number of candidates for fixed data, area and spectral estimates, and sufficient one-sided tests for uniqueness. Finite cardinality for each data set is compatible with cardinalities unbounded across data sets. Interval checks support only the stated constants and configurations. The historical catalogue records hypotheses and statuses from the original investigations.

## 4  Questions left open by the construction

A single Jordan component, a prohibition on shared components, and restrictions on component count, diameter or arrangement change the question. The construction does not determine the minimum number of components needed for ambiguity. It does not establish stability of exact equality under manufacturing errors or produce a pair indistinguishable at every incidence or frequency.

## 5  Reading order for verification

Start with the assembly of the field in Section 3 of the paper. Check the critical bandwidth in Section 1 and the full interaction estimate in Section 2. For the formal claim, follow solves and answer in Neutral.lean back to the construction. The research history and supplement can be read independently. The main theorem does not depend on them.
