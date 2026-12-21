# One wave, two nodal walls

[中文入口](README.zh.md) · [中文合订本](docs/volume.zh.pdf) · [Collected edition](docs/volume.en.pdf) · [Paper PDF](docs/paper.en.pdf) · [Lean 4 and replay](lean/README.md) · [All documents](docs/README.md)

**A single prescribed plane wave need not determine a planar sound-soft obstacle with finitely many components, even with exact complex far-field data in every observation direction.** This repository gives an existence proof and a Lean 4 formalization. Each constructed obstacle is disconnected and has a connected exterior. **The case of one Jordan domain remains undecided by this example.**

![Two obstacles share an array of disks. The central component is enlarged to an outer nodal wall.](docs/figures/geometry.en.png)

*Schematic. The total field already vanishes on the dashed curve at left. Filling the center up to that curve leaves the wave in the remaining exterior unchanged. Counts, radii and shapes do not specify a certified physical device.*

## Theorem

For each wavenumber $k>0$ and unit incident direction $d$, there exist a nonempty finite array $B$ of shared passive sound-soft disks and two bounded regular real-analytic Jordan domains $H,O$. The closure of the inner domain lies inside the outer domain. The disks have positive separation from the outer domain, and component closures are pairwise disjoint within each configuration. Set

```math
 D_- = B\sqcup H,\qquad D_+ = B\sqcup O .
```

For the same unit plane wave $e^{ikd\cdot x}$, the total fields agree pointwise in the common exterior. The scattered field satisfies the Sommerfeld radiation condition. In particular,

```math
 D_-\subsetneq D_+,\quad \overline{D_-}\subsetneq\overline{D_+},
 \qquad F_{D_-}(\omega;d,k)=F_{D_+}(\omega;d,k)\quad(\omega\in S^1).
```

The common disks coincide exactly. Consequently the closure of the smaller obstacle is not contained in the larger open obstacle. The pair may depend on the prescribed wavenumber and direction.

## Why the data agree

1. The first angular Bessel mode has two concentric nodal circles. For local backgrounds close to this reference wave, a real-linear inverse and flux conservation allow both walls to deform together while remaining exact nodal walls.
2. A finite passive array creates the required local background from the one incident wave. Discrete oscillatory estimates control interactions, and the boundary integral equation keeps every angular mode.
3. A fixed point for one finite array accounts for multiple scattering between center and disks. The solution for the first configuration already satisfies the second boundary condition. Restrict it to the smaller exterior.

## Reading and verification

| Purpose | English | 中文 |
|---|---|---|
| Read the collection | [65-page PDF](docs/volume.en.pdf) | [51 页 PDF](docs/volume.zh.pdf) |
| Check the theorem | [Paper](docs/paper.en.md) · [PDF](docs/paper.en.pdf) | [主文](docs/paper.zh.md) · [PDF](docs/paper.zh.pdf) |
| Follow the proof | [Proof guide](docs/proof.en.md) · [Scope](docs/results.en.md) | [证明导读](docs/proof.zh.md) · [结论与边界](docs/results.zh.md) |
| Start as a student | [High school](docs/school.en.md) · [Undergraduate](docs/college.en.md) | [高中](docs/school.zh.md) · [数学本科](docs/college.zh.md) |
| Explore further | [Supplement](docs/supplement.en.md) · [Seven companion notes](docs/notes.en.md) | [数学补篇](docs/supplement.zh.md) · [七篇笔记](docs/notes.zh.md) |
| Trace the turn in the research | [AI-assisted history](docs/history.en.md) · [Timeline](catalog/timeline/README.md) · [Review](docs/review.en.md) | [研究史](docs/history.zh.md) · [修订与审查](docs/review.zh.md) |
| Read the code | [Formalization](docs/lean.en.md) · [Replay](lean/README.md) | [形式化导读](docs/lean.zh.md) · [回放](lean/README.zh.md) |
| Look up a claim | [Catalogue](catalog/README.md) · [Diagnostics and interval checks](diagnostics/README.md) | [命题与依赖](catalog/README.zh.md) · [诊断与区间计算](diagnostics/README.zh.md) |

Download and extract the repository, then open [Offline search](catalog/search.html) · [Instructions](catalog/README.md). Try T1717, FPW.refutation or “critical bandwidth” to locate statements, dependencies and source lines.

## Evidence and limitations

- The [real-plane statement](lean/check/Neutral.lean) spells out the geometry, equation, complex data in every direction and radiation condition. Read `answer`, then the [primary match](lean/check/LocalMatch.lean) and [the forward map](lean/FPW/ForwardMap.lean).
- The main result was checked with Lean 4.31.0 and Mathlib v4.31.0. Axiom dependencies at the main endpoints are confined to `propext`, `Classical.choice` and `Quot.sound`. The repository contains one complete Lean project. Rebuilds reused pinned third-party dependencies. See [release checks](lean/release-checks/README.md).
- The supplement constructs arbitrarily large finite families as the datum varies. The companion notes prove finiteness for each fixed datum. These are different quantifiers. These extensions, the historical ledger and numerical diagnostics are separate from the formalized main theorem.
- The manuscripts are unsigned and open for review. Two isolated AI review rounds are documented. No external mathematical peer review is claimed. Gemini on Vertex AI assisted with bilingual editing.
- [Integrity and tools](tools/README.md) · [File checksums](SHA256SUMS) · [Download the repository as a ZIP](https://github.com/holdonyb/fpw-two-walls/archive/refs/heads/main.zip)
