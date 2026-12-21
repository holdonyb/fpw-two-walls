# From a uniqueness conjecture to two nodal walls

[中文](history.zh.md) · [PDF](history.en.pdf) · [TeX](tex/history.en.tex) · [Index / 目录](README.md)

This account reconstructs the research from saved mathematical records. A PI number labels a documented derivation, check or revision. A T number identifies an entry in the [historical ledger](../catalog/README.md). Dates follow the project records. Some tests refuted a conjecture. Others identified a gap in a particular argument.

## 1　The initial objective and the conditions that stayed fixed

The handoff materials around 7 December 2026 already fixed the experiment. A planar sound-soft obstacle could have any finite number of regular real-analytic Jordan components with pairwise disjoint closures. One wavenumber, direction and unit amplitude were prescribed. The observations were the complex far field in every viewing direction. The aim was to prove distinct open sets could always be distinguished, or construct a rigorous counterexample. Successive plans kept the same physical problem. That decision matters for the shared disks used later.

There was a good reason to try uniqueness first. Rellich's theorem identifies the two total fields in the common unbounded exterior whenever the far fields coincide. New boundary arcs between the obstacles must be nodal arcs of that field. Simultaneous vanishing of both real components of a complex field along a curve appeared very restrictive.

Early tasks included continuation along analytic walls, comparing normal traces, checking foci and equivalent sources, and treating regions hidden behind an outer contour. Plans and working notes on Cauchy circles, curved seams, coupled walls and remote pockets fed into a dependency ledger organized by claims. T0074 concerns transport across junctions of distinct true walls. T0075 proposes a universal exclusion of full-component replacements. T0076 is the original universal uniqueness claim.

## 2　8–12 December　Testing the jump from local to global

AI-assisted work paired a proposed argument with separate checks, followed by decisions on its exact scope. Recurring tests reversed normals, removed phases, moved centers, let two projections wind around different loops, or compared a small residual with exact vanishing on a sampling grid. Scripts helped expose errors and verify constants. The mathematical conclusions still required arguments covering all their quantifiers.

**Why local injectivity was insufficient.** PI44 studied the shape derivative. For a normal displacement the boundary datum of the variation contains the displacement times the normal derivative of the true field. A vanishing far field, unique continuation and analyticity of the normal derivative can rule out a silent first-order displacement. Two separated configurations can still have the same image. Even in finite dimensions, $`t\mapsto(\cos t,\sin t)`$ has nowhere vanishing derivative and returns to its starting point.

**Why the incident wave matters.** Work around PI92 compared Herglotz trace spaces with the actual plane wave. A smooth angular density can approximate locally what an atom in one direction produces. Approximation alone cannot establish an exact range, kernel or boundary matching statement. PI110 and PI118 examined nonunique representations by equivalent sources and complex Cauchy data on a free boundary.

## 3　13–16 December　Separating two geometric mechanisms

**Crossing walls.** Where distinct walls meet, the question is whether a field known on a visible arc can be carried around a full loop. The analysis used real-analytic continuation, discrete angular orders, integral identities, characteristic slices and winding numbers. The joint complement of several components can contain hidden bounded regions. Two complex paths returning to one planar point can also accumulate different integer periods. Reachability, equality of branches and physical zero boundary values each require proof.

**Nested walls.** Replace a central domain $`H`$ by $`O`$ with the background $`B`$ unchanged. The difference region is $`O\setminus\overline H`$. An eigenfunction vanishing on both walls is necessary. It also has to match the normal derivative $`Q_d`$ of the actual total field of the larger configuration on the outer wall. If $`Y`$ denotes the space of such outer normal traces of shell eigenfunctions, the key question is whether $`Q_d`$ can belong to $`Y`$.

Many conditional results came from this period. Work around PI220–264 treated component periods, companion coordinates, collars, flux and possible nodal curves. Starting around PI265 the ledger separated corner restrictions, shell data, characteristic directions, coverings and continuation. These results narrowed the possibilities without establishing universal mismatch for arbitrary backgrounds.

## 4　17–20 December　Learning from failure records

Version 17 divided the remaining questions into five branches. Tests asked what information came from the one prescribed experiment, what depended on a chosen continuation and what held only for restricted geometry. PI327 corrected a choice of base point and connected component in the complement of a shadow. PI409 found an excessively high numerical threshold. Changing the threshold repaired only that test.

PI421 required recording the first invalid inference and switching observations, physical regions, operator representations or branch information. This separated an unsuccessful argument from an impossible geometry. Double-wall examples around PI430 provided a mechanism worth keeping. A local standing wave can have two exact nodal curves, but subtracting the prescribed plane wave from it will generally fail the radiation condition.

PI432 illustrated a different pitfall with translations. Translating an obstacle multiplies its complex far field by an angular phase while leaving the intensity unchanged. Keeping only intensity and selected transport moments can discard information needed to distinguish shapes. PI444, PI456 and PI516–518 examined shrinking cores, access paths and discrete exceptions. PI488–505 studied random paths, growth orders and premature termination under a change of measure. Even after the stopping-time correction, cases of integer order, infinite order or nonpoint targets remained. These branches did not yield a universal proof.

## 5　21 December　From asking whether matching is possible to making it happen

PI519–524 gave positive results. Differences of area and spectral counts pay for the steps of a binary partition of candidates. Each realizable datum has finitely many admissible candidates, even without an a priori bound on the number of components. The argument did not reduce that finite number to one. PI522 also refuted an auxiliary claim that strict convexity forces forward current everywhere. The criteria and constants are collected in the [companion notes](notes.en.md).

The turn came from constructing a witness for $`Q_d\in Y`$. Start from the two simple nodal circles of $`J_1(r)e^{i\theta}`$ and allow them to deform together. Invert the real-linear equations on all nonzero modes and use flux conservation to recover the last real scalar. The required condition is now open. Whenever the local background is sufficiently close to the reference mode, the two walls can be solved for exactly. The task becomes producing such a background from one plane wave.

A complementary argument produced a ring of finitely many passive sound-soft disks. Encoding angular weights in the radii leaves the desired first harmonic as the slow term of the local sum. A discrete oscillatory estimate controls interactions. The boundary integral equation solves for the other angular modes. The central outgoing field feeds back to the disks, and the coupled equations admit an exact fixed point for a fixed finite array. PI525 thus provides two actual obstacles. The physical field of the first vanishes on the outer wall of the second.

This construction refutes both the original universal statement and the proposed $`Q_d\notin Y`$ for arbitrary common backgrounds. It leaves the general crossing-wall transport question undecided. The previous graph preserves the final state of the affirmative attempt. The refutation is recorded separately.

## 6　From a derivation to review and machine checking

Revisions of PI525 expanded convergence of outgoing modes, multiplication in moving coordinates, independence of the two phases and the exact inclusion relations. PI526 separated further spectral, incident-measure and replication results. For each $`q`$ one can produce at least $`2^q`$ candidates for the same datum, with the datum depending on $`q`$. This is compatible with finiteness for each fixed datum.

PI527 records two isolated AI mathematical reviews. The first received the proposed construction and rederived the argument before comparing with version two. The second read the third manuscript in full before consulting the earlier objections. An additional supplied review served as supporting evidence. See the [revision record](review.en.md). Reviews within the same model family can share blind spots.

PI528 produced a complete Lean 4 project. PI529 cross-checked another implementation that shared part of its code. This release uses the PI528 project with separate checks. A real-coordinate specification importing only Mathlib spells out the quantifiers, geometry, unit incident wave, radiation and far-field conditions. The library must supply a witness without additional mathematical assumptions. Compilation, axiom inspection, kernel replay and checking mathematical meaning play different roles.

## 7　What this record allows a reader to check

The public materials preserve the history of claims, scope decisions, dependencies, counterexamples and corrections alongside the paper, supplement, programs and formal source. The ledger has 1,725 main entries and 58 side questions. Some are unresolved or refuted conjectures. Identifiers let readers follow changes of scope. For full arguments start with the paper and supplement.

AI assisted with proposed arguments, adversarial testing, programs, formalization and review. Gemini on Vertex AI assisted with English editing and translation of the ledger for publication. Mathematical formulas were retained in editing and source languages are marked in the bilingual ledger. The account reconstructs the work from technical records and omits private correspondence and internal deliberations. The manuscripts currently carry no author names. No external peer review is claimed.
