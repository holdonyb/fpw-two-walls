# Numerical diagnostics and interval computations

[中文](README.zh.md) · [Home](../README.md) · [Paper](../docs/paper.en.md) · [Supplement](../docs/supplement.en.md) · [Seven notes](../docs/notes.en.md) · [Lean checks](../lean/README.md)

Create and activate a separate Python 3.11 environment. Run from the repository root. Versions are in [requirements.txt](requirements.txt). The driver sets single-threaded numerical library variables in each child process. Checks run in isolated mode with assertions enabled.

```sh
python -m pip install -r diagnostics/requirements.txt
python -I -B -W error -X utf8 diagnostics/run.py
python -I -B -W error -X utf8 diagnostics/run.py --all
```

The first run checks five examples for PI525 and PI526. The `--all` run includes eight more. See [one execution record](tested.log) for input hashes and output. Last floating-point digits may depend on the platform. The alternate [check_pi525_526_suite.py](check_pi525_526_suite.py) driver emits a JSON summary of the same five programs. They are counted only once.

| Topic | Checks |
|---|---|
| PI519 and PI521 | Finite families, geometric grouping and min–max accounting. Grid models make no claim of physical realizability |
| PI520 | Sampled currents and a separate interval certificate for a specified pair of disks. Sampling alone gives no rigorous enclosure |
| PI522 | Backflow near a noncircular wall and logarithmic product integration |
| PI523 and PI524 | One-sided size, energy and tangential zero-trace criteria. Rigorous comparisons depend on the intervals and analytic tail bounds in the scripts |
| PI525 | Ring phases, interaction scales, shape linearization and modes |
| PI526 | Selected finite tests related to sparse arrays, spectral splitting, conjugate measures and replication |

Finite computations can reveal sign, quantifier or constant errors. They do not produce a fabrication-ready geometry with certified exact equality of far fields. The existence result is supported by mathematical arguments and the corresponding machine proof.
