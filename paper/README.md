# Nonuniqueness in planar inverse obstacle scattering for a single incident plane wave

**Peijie Yin** · SenseDynamics.ai

[Read the paper (21 pages)](Yin-Nonuniqueness-Planar-Scattering.pdf) · [Download PDF](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.2.0/Yin-Nonuniqueness-Planar-Scattering.pdf) · [Download LaTeX sources](https://github.com/holdonyb/fpw-two-walls/releases/download/v1.2.0/Yin-Nonuniqueness-Planar-Scattering-source.zip) · [中文导读](../docs/proof.zh.md)

## Three questions

1. **How can two different obstacles produce the same field?** Sections 1–3 construct a wave that vanishes on two nested curves. A finite array of passive disks, common to both obstacles, makes this possible with a single prescribed plane wave. The exterior stays connected in both configurations. The question for one Jordan domain remains open here.
2. **What has to resonate?** Sections 4–7 distinguish the region between the two curves from the individual obstacle components. The construction can keep every individual component nonresonant while the intervening shell supports two independent modes.
3. **How many obstacles can fit one measurement?** Section 8 proves finiteness for each realizable far-field pattern and constructs examples with arbitrarily many alternatives as the pattern varies. Section 9 gives a second way to synthesize a local field.

The [Lean 4 proof](../lean/README.md) covers the main nonuniqueness result in Theorem 1. The paper gives analytic proofs of the additional spectral and counting results. The earlier [short version](../docs/paper.en.md) remains available with the [bilingual guides](../docs/README.md).

## Build the PDF

Keep [main.tex](main.tex) and [geometry.pdf](geometry.pdf) together. Run the following command in that directory three times to resolve the cross-references and bookmarks.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
```

The bibliography is included in the TeX file. The published PDF was compiled with TeX Live 2022.
