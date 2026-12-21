# Replaying the Lean 4 proof

[中文](README.zh.md) · [Home](../README.md) · [Mathematics and code](../docs/lean.en.md) · [Full module list](../catalog/lean/primary.en.md)

## Start with the statement

1. Read [check/Neutral.lean](check/Neutral.lean) first. It imports only Mathlib. On `ℝ × ℝ`, `admissible` states the geometry and `solves` gives the unit incident field, Helmholtz equation, sound-soft trace, Sommerfeld condition and uniform remainder for the complex far field in every direction. In `answer` the wavenumber and incident direction come before the two distinct nonempty obstacles and their shared scattered field and far field.
2. [check/LocalMatch.lean](check/LocalMatch.lean) derives `TwoWallsTest.matched_local` and `TwoWallsTest.rejected_local` from [FPW.real_plane_counterexamples](FPW/RealPlane.lean), one clause at a time. These short files let readers check how the statement represents the original problem.
3. [FPW.lean](FPW.lean) imports the proof library. See [Counterexample](FPW/Counterexample.lean) and [Expanded](FPW/Expanded.lean) for the construction. [ForwardMap](FPW/ForwardMap.lean) proves uniqueness of the data for a fixed obstacle and failure of injectivity on realizable obstacles.
4. [check/LayerCheck.lean](check/LayerCheck.lean) checks the moving inner wall layer operator and its inverse separately. All three checks use the same project or its dependencies. The main proof imports none of the checks.

## Build and replay

Use Elan with Lean 4.31.0, the [pinned Mathlib and other dependencies](lake-manifest.json), Python 3.11 and optionally PowerShell 7. The first installation needs network access and sufficient disk space. Start at the repository root.

```sh
cd lean
lake exe cache get
pwsh -NoProfile -File ./verify.ps1 -Threads 3 -Fresh
python -I -B -W error -X utf8 check_contract.py --threads 3
```

Without PowerShell, run the following inside `lean` and require success after each command.

```sh
lake --no-ansi --wfail build FPW
lake --no-ansi --wfail --no-build build FPW
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env leanchecker -v FPW
lake env leanchecker --fresh -v FPW
python -I -B -W error -X utf8 check_contract.py --threads 3
```

[verify.ps1](verify.ps1) also compares the source module list to the audit and per-module replay logs. [check_contract.py](check_contract.py) excludes the compiled project from the search path while compiling the real-plane specification. It then exposes the compiled library for the other two checks. Each command must exit successfully. Runs write to `record`. See the [release checks](release-checks/README.md).

## What was checked

[Audit.lean](Audit.lean) traverses 7,194 declaration entries across 164 project modules, rejects project axioms and checks that axiom dependencies stay within `propext`, `Classical.choice` and `Quot.sound`. The 5,841 entries classified as theorems include generated helpers. To print additional statements run `lake env lean Inspect.lean`.

`--fresh` rebuilds the checker environment. This build used a cache for the pinned third-party dependencies. The statement, its physical interpretation and the written argument also require human scrutiny. The admissible class allows finitely many components. Both examples are disconnected with connected exteriors. The supplement, historical work and readers have not been formalized in full.
