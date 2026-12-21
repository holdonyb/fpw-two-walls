# One wave, two nodal walls

**[Nonuniqueness in planar inverse obstacle scattering for a single incident plane wave](paper/Yin-Nonuniqueness-Planar-Scattering.pdf)**

Peijie Yin · SenseDynamics.ai · [Download the full paper (PDF, 21 pages)](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.2.0/Yin-Nonuniqueness-Planar-Scattering.pdf) · [LaTeX source](paper/)

[中文入口](README.zh.md) · [中文合订本](docs/volume.zh.pdf) · [Collected edition](docs/volume.en.pdf) · [Lean 4 and replay](lean/README.md) · [All documents](docs/README.md)

**A single prescribed plane wave need not determine a planar sound-soft obstacle with finitely many components, even with exact complex far-field data in every observation direction.** This repository gives an existence proof and a Lean 4 formalization. Each constructed obstacle is disconnected and has a connected exterior. **The case of one Jordan domain remains undecided by this example.**

![Two obstacles share an array of disks. The central component is enlarged to an outer nodal wall.](docs/figures/samefield.en.png)

*Put a receiver at X. Fill the center up to the dashed curve on the left. Both readings at X survive the change. Disk counts, sizes and distances are schematic.*

## How can changing disk sizes steer the sum of the echoes?

Draw four arrows of length two, pointing right, up, left and down. Head to tail they return to the start. Now change only their lengths. Make the first one a unit longer and the third one a unit shorter. The vertical pair still cancels. The horizontal pair leaves 3 − 1 = 2. Divide by four and the average points half a unit to the right.

There is a catch. The arriving wave itself changes phase from disk to disk. The arrow pointing right at one position could point left at the next. How do you build that into a radius? Open [the English volume](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/volume.en.pdf) at question 9 on page 3. Its links take you to the arrows (p. 124), the modulation calculation (p. 175) and the phase picked up along each leg of the journey (p. 41).

- [Background](docs/background.en.md) · [Download the 24 lessons](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/background.en.pdf). Each reader links directly to the lesson it uses. Try the heat-flow problem to see how shrinking a radius a thousandfold can halve a response. Then derive the new constant for waves.
- [High school](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/school.en.pdf) starts with a second of changing pressure. Can you tell from two snapshots where you could build a wall?
- [Undergraduate](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/college.en.pdf) asks how to tune a nearly silent circle to exact silence. By §4 you can calculate which way both curves should move at 45°.
- [Proof guide](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/proof.en.pdf) asks how an argument can rule out many incident fields and still miss one beam, and why checking the first hundred ripples leaves a gap.

[Download the bilingual lab](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.1.0/lab.html) and open it in a browser offline. Move the probe, change the time, vary the number of directions and adjust the walls. You can also browse the [figures and data](docs/figures/README.md) or [repeat the worked examples](tools/worked_examples.py).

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
| Read the collection | [209-page PDF](docs/volume.en.pdf) | [195 页 PDF](docs/volume.zh.pdf) |
| Read the full paper | [21-page PDF](paper/Yin-Nonuniqueness-Planar-Scattering.pdf) · [Source and section guide](paper/) | [英文论文全文](paper/Yin-Nonuniqueness-Planar-Scattering.pdf) |
| Check the shorter proof | [Text](docs/paper.en.md) · [11-page PDF](docs/paper.en.pdf) | [主文](docs/paper.zh.md) · [PDF](docs/paper.zh.pdf) |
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
- The full paper is a preprint. Two isolated AI review rounds are documented. The preprint has not undergone external peer review. The paper describes the use of AI in the research, formalization and writing.
- [Integrity and tools](tools/README.md) · [File checksums](SHA256SUMS) · [Download the repository as a ZIP](https://github.com/holdonyb/fpw-two-walls/archive/refs/heads/main.zip)
