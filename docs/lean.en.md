# Reading the Lean 4 proof from the real-plane statement

[中文](lean.zh.md) · [PDF](lean.en.pdf) · [TeX](tex/lean.en.tex) · [Index / 目录](README.md)

Start with the [independently stated problem](../lean/check/Neutral.lean), then inspect [how the proof library supplies a witness](../lean/check/LocalMatch.lean). This release uses one Lake project. See the [build instructions](../lean/README.md) and the [catalogue](../catalog/README.md) of modules, declaration types, source lines and direct dependencies.

## 1　What does the machine check?

`Neutral.lean` imports only Mathlib modules. A point is a pair of real numbers. The unit direction constraint is $`d_1^2+d_2^2=1`$. The dot product is expanded in coordinates, so the default norm on a product type does not set the unit circle.

**Geometry.** `admissible` requires a connected exterior and finitely many bounded connected open components with pairwise disjoint closures. Each frontier is exactly the image of a real-analytic parametrization with nowhere vanishing derivative. Two parameter values give the same point precisely when their difference is an integer multiple of $`2\pi`$. The definition of `collision` also requires both sets to be nonempty and strictly nested, with strict inclusion of closures in the same direction. Containment of the smaller closure in the larger open set is not required.

**Equations.** The definition `solves` starts with $`u(x)=\exp(ik(d_1x_1+d_2x_2))+s(x)`$. It requires continuity on the complement of the open obstacle, zero values on the whole boundary and $`C^2`$ regularity on the complement of the closed obstacle. Iterated Fréchet derivatives in the two coordinate directions give $`\Delta u+k^2u=0`$. The radiation condition uses the derivative on $`t\mapsto te`$, with a common threshold for all unit $`e`$. It further requires common $`C,R>0`$ such that

```math
\left|\sqrt r\,e^{-ikr}s(re)-F(e)\right|\le C/r
 \quad (r\ge R,\ |e|=1).
```

This implies the usual remainder tending to zero.

**Quantifiers.** The predicate `uniqueAt` compares any two admissible solutions for the same $`k,d`$, testing the far fields only on unit directions. The proposition `answer` quantifies over $`k>0`$ and a unit $`d`$ before supplying $`D,E,s,F`$. One pair $`s,F`$ satisfies both instances of `solves`. Lean functions can be total on the plane, with their values constrained only on specified sets. The lemma `defeats` gives nonuniqueness at each parameter pair. The lemma `neg` yields the negation of the universal statement.

## 2　From a physical field to the refutation

**Construction.** The file `Counterexample.lean` in `lean/FPW` supplies the center densities required by `WallProblemCenter`. Three modules return to real coordinates. They are `Contract`, `Coordinates` and `RealPlane`. The comparison file `LocalMatch.lean` proves `TwoWallsTest.matched_local` and `rejected_local`. Section 5 explains why the forward data are unique.

**Check the witnesses.** In [RealPlane.lean](../lean/FPW/RealPlane.lean) start with the type of `real_plane_counterexamples`. Extract the two open sets, the scattered field, the far field and the total field. A single assertion applies to both obstacles. The matching file uses it once for each set. The proof reverses the union equality, separates analyticity from nonvanishing of the boundary derivative, and substitutes the total field into the equation.

**The final step.** The two solutions share a single far-field function, so equality on the unit circle follows by reflexivity. Uniqueness at the prescribed parameters would imply equality of the two sets, contradicting strict inclusion. Neither the geometry nor the definition of solution assumes nonuniqueness.

## 3　Where the mathematical steps appear

**Reference mode and geometry.** The modules `BesselZeros`, `HankelPhysical`, `HankelOrders`, `NicholsonIdentity`, `ModeBlock` and `ModeBanach` cover reference zeros, outgoing radial functions, the strict comparison of modes and the bounded inverse. The modules `ShapeGeometry`, `ExteriorConnected`, `Geometry`, `PhysicalAssembly` and `Scaling` handle the two true walls, closures, separation, connected exteriors and prescribed physical parameters.

**Center solver.** The paper uses the outgoing boundary operator on a fixed outer circle. The Lean project uses layer potentials to construct the physical solution. The modules `WallLayerKernel`, `WallDivide` and `WallLayerShape` control diagonal singularities on the moving curve. The function `WallDiagonal.sourceRadius` uses an auxiliary inner radius $`a/2`$ for $`|n|=1`$ and $`a`$ for the other modes. This handles both resonant modes at $`J_1(a)=0`$. The module `WallSolve` constructs the corrected inverse, and `DeformedRadiator` and related modules check the physical field. The auxiliary sources lie inside the central obstacle. The exterior equation remains homogeneous.

A separate check in `LayerCheck.lean` combines analyticity, both inverse identities and the physical trace. For the corrected trace operator $`A(g)`$, locally $`I(g)=-\operatorname{response}(g)`$ satisfies $`A(g)I(g)q=q,\ I(g)A(g)f=f`$. The minus sign comes from $`Af=-q`$. Continuity upgrades an almost-everywhere identity for the integral trace to the pointwise boundary condition in `WallSolve.response_pointwise`. Invertibility of the corrected operator near the reference circle suffices.

**Width and wall selection.** The modules `StripKernel`, `StripInverse`, `StripCauchy` and `WallModesODE` connect the true Fourier modes with real-cylinder estimates. The module `WallProjection` shifts modes, `ImplicitWall` solves the projected problem, and `WallFlux.recover_zero` removes the remaining scalar. The modules `CenterSolveRotation` and `WallRecovery` establish real analyticity. The Lean project represents regular local waves by two-sided coefficients in `RegularInput` and `RegularEvaluation`, and takes a larger working radius $`10(1+b+ae^{2L})`$. Rotation regularity is verified for the inputs used.

**Physical disks and feedback.** The modules `RingGeometry`, `Oscillation` and `Circulant` handle the array and its interactions. The modules `CircleSelf`, `CrossDisk` and `HankelArrayInverse` solve the full boundary problem including nonconstant modes. The modules `FocusSums` and `FocusWall` cover discrete sums, approximation and disk traces. The modules `ArrayCoupling`, `CenterCoupling`, `FeedbackAssembly`, `CoupledSelection` and `PhysicalReduction` choose finite parameters meeting the constraints together. In `Realization` the theorem `LocalLaws.realize` assembles the fields for a common effective input.

## 4　What can be counted?

Lean and Mathlib are pinned to version 4.31.0. Including the root module, the public project contains 164 modules and 7,194 declaration entries, of which 5,841 are classified as theorems. The counts include generated helpers. Identify an entry by its module and name. The separate specification, matching proof and layer-potential check are compiled and replayed outside the library root.

Tracing axioms through the declarations gives only `propext`, `Classical.choice` and `Quot.sound` at the main endpoints. Ordinary replay checks the project module set. The command `leanchecker --fresh` replays the import closure in an empty environment. The build reused existing pinned third-party dependencies. Both replays use the same Lean kernel. External mathematical peer review is a separate step.

## 5　From pairs of solutions to a far-field map

See `ForwardMap.lean` in the project. The theorem `Solution.sameData` gives the same far field for any two admissible solutions on the same configuration. The module `Difference` and the `Flux` modules handle cutoffs, weak integration, the radial flux limit and pointwise equality by continuity. The required property is single-valuedness of the far-field data. The domain of `farFieldMap` consists of realizable configurations. The theorems `farFieldMap_not_injective` and `no_injective_solver` give map versions. The witnesses supply existence on both sides without a general solvability axiom.

The formalization verifies the main conclusion. Spectral splitting, replication, equal-radius disks in PI526 and the seven companion notes each require their own arguments. Their formal verification does not follow from the main theorem.
