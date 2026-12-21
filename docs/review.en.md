# From a proposed counterexample to a checkable claim

[中文](review.zh.md) · [PDF](review.en.pdf) · [TeX](tex/review.en.tex) · [Index / 目录](README.md)

This note records the versions of PI525, objections, repairs and the limits of the evidence. First check the problem, then the steps where an exact statement could slip into an approximation. The public paper is based on version three with a new title, background references and clarifications from review. The English text follows the same mathematical structure. The public editions differ in bytes from the review manuscript.

## 1　Check the quantifiers first

Each candidate may be a finite union of regular real-analytic Jordan domains with pairwise disjoint closures. The two experiments may share components. The geometry is chosen after $`k,d`$ are fixed. The central walls are separated by a positive distance. The common disks agree one by one. The open sets and their closures are strictly different. Both exteriors are connected.

Several changes would invalidate the argument. Prohibiting shared components would remove the synthesis array. Directly using the local $`J_1(r)e^{i\theta}`$ as a global incident field would violate the single unit plane-wave condition. Finite angular samples or small residuals could not establish pointwise equality. Section 3 constructs the physical field explicitly from the coupled solutions.

## 2　How the two written reviews were conducted

The first review was given the goal, shape parameters and disk design, with the manuscript derivation withheld. An independent derivation was returned before the comparison with version two. This tested whether the proposed design could be justified. The design itself was disclosed.

The second review used a context without the first derivation. It checked version three against the problem and shell definitions, then consulted version two and earlier objections. PI527 records both rounds. An additional adversarial review supplied to the project supported the central estimates and flagged wording issues. It is not counted as another local round.

Both written reviews used AI within the same model family. They can share errors and do not substitute for external peer review. The formal review count for the historical affirmative route remains zero. These reviews of the counterexample, the Lean checks and the historical count are separate records.

## 3　Substantive objections and their resolution

**Infinite exterior expansion.** The circular expansion in version two needed control of infinite sums on compact annuli. Version three expanded the outgoing quotient and radial derivative estimates. The public edition specifies $`|H_n^{(1)}(r)/H_n^{(1)}(r_0)|\le1`$ for $`r\ge r_0>0`$. At fixed $`r`$, the unnormalized $`|H_n^{(1)}(r)|`$ has no common bound over all orders.

**Moving coordinates.** General two-dimensional $`H^1`$ is not a multiplication algebra. A $`W^{1,\infty}`$ bound on the displacement gives multiplication on $`H^1`$. In the separated-circle Green representation one source angular derivative suffices while keeping $`s`$ target angular derivatives. This allows pairing with the weak inner normal trace. The outward normal of the cylinder at its inner end is $`-\partial_x`$. The normal from the central solid into the shell corresponds to $`+\partial_x`$.

**Critical exponential weight.** A width $`L-\varepsilon`$ would cost an unbounded $`e^{\varepsilon|n|}`$ in the inverse. On the real cylinder the slope of $`d(x)=\min(x,T-x)`$ has magnitude at most one, so the weighted high-mode Green kernel still gives $`T/(2|n|)`$. Unweighted uniqueness identifies the actual solution. This step does not presuppose zero outer trace.

**Matrices and the constant mode.** Put $`t=e^{-nL}`$. The change from shape coefficients to wall displacements first applies $`\frac12\begin{pmatrix}1&t^2\\1&1\end{pmatrix}`$. The paired derivative matrix in (5) then acts on the resulting coordinates. Both inverse bounds must be uniform. A separate check on the constant mode follows from the Bessel equation

```math
\frac{d}{dr}\big((rJ'_1)^2+(r^2-1)J_1^2\big)=2rJ_1^2.
```

Integrating between $`a,b`$ gives $`b^2J'_1(b)^2>a^2J'_1(a)^2`$. Together with the Wronskian this excludes degeneration of the real constant mode. The flux identity removes the remaining imaginary constant mode.

**Angular disk densities.** Passing from angular probability measure with kernel $`H_0^{(1)}`$ to arc length with kernel $`iH_0^{(1)}/4`$ changes the density to $`-2i\mu/(\pi\rho)`$. Every radius is positive for a finite configuration. No uniform arc-length density bound over all array sizes is needed. Discrete oscillatory sums control the interactions on averages. The full equation keeps nonconstant modes. Angular quadrature aliasing is small and generally nonzero.

**Order and feedback.** Increasing $`N`$ at fixed $`M`$ retains $`p/\lambda_N`$ in the background. Choose the shape neighborhood first, then $`M`$, then one finite $`N`$ meeting every constraint. A useful alternative check is to iterate directly on the background ball

```math
v\longmapsto \frac{p+K_Np}{\lambda_N}+K_Ns_{\mathcal G(v)}[v].
```

Bounded derivatives of local wall selection, bounded inputs on the ball and small return norms in the shape and input variables give a contraction. Both orders of elimination retain multiple scattering between center and array.

**Spectral phases.** Taking a far limit only at $`X_1=0`$ kills just one real coefficient. A second choice $`X_1=\pi/2`$ and decay of the correction as $`X_2\to+\infty`$ give independence of the two real phases. The paper proves multiplicity at least two. The supplement treats exact multiplicity two.

## 4　Layers of evidence

**Mathematical text.** The [paper](paper.en.md) and [proof guide](proof.en.md) give the refutation. The [supplement](supplement.en.md) and [seven notes](notes.en.md) have their own arguments. Verification of the main conclusion does not certify these extensions.

**Machine checking.** The [real-coordinate statement](../lean/check/Neutral.lean) was written separately. A [matching proof](../lean/check/LocalMatch.lean) derives the witnesses from the published project without extra mathematical hypotheses. Both the main theorem and a separate layer check can be replayed. See the [formalization guide](lean.en.md) and [replay commands](../lean/README.md).

**Diagnostics.** The [programs](../diagnostics/README.md) check signs, normalizations, oscillatory sums and particular interval bounds. Finite array sizes alone cannot establish asymptotic theorems. The existence argument does not rely on plot accuracy.

**Editing.** Gemini on Vertex AI assisted with bilingual preparation. Mathematical expressions were preserved separately, and statements, equation labels and boundary conditions were compared across editions. The ledger translations aid lookup alongside originals and historical assessments. The public edition omits private correspondence and local credentials.
