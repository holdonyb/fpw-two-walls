# Checking and rebuilding the materials

[中文](README.zh.md) · [Home](../README.md) · [Papers and readers](../docs/README.md) · [Lean 4 replay](../lean/README.md)

## Start with the downloaded files

Run these commands at the root of the extracted repository. Both work offline with the Python 3.11 standard library.

```sh
python -I -B -W error -X utf8 tools/verify.py
python -I -B -W error -X utf8 tools/find.py T1717 --deps
```

[verify.py](verify.py) checks the bytes listed in [SHA256SUMS](../SHA256SUMS), internal document links, individual module inventories against the combined catalogue, Lean module lists and recorded replay results. It also follows references in the research ledger and matches the digests of the 13 diagnostic scripts. It also compares the 364 pairs of displayed TeX blocks in the two editions, including both home pages, after removing translated text, spacing and terminal periods. This test does not cover inline mathematics or evaluate the proof. It runs neither Lean nor any network command. The manifest excludes itself and does not authenticate its own origin. Extra local build output is ignored. Keep the original line endings.

To run the computations independently, follow the [Lean replay](../lean/README.md) and [diagnostics](../diagnostics/README.md) instructions. See the [catalogue](../catalog/README.md) for examples of queries by record number, Lean name and dependency.

## Regenerate the declaration catalogue

Once the Lean project has been built, run this Python snippet from the repository root. The export uses a temporary file. The last command rewrites the local `catalog/lean/` files.

```python
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path.cwd()
with tempfile.TemporaryDirectory() as tmp:
    dest = Path(tmp, "primary.log")
    with dest.open("wb") as out:
        subprocess.run(["lake", "env", "lean", str(root / "tools/DeclIndex.lean")],
                       cwd=root / "lean", stdout=out, check=True)
    subprocess.run([sys.executable, "-I", "-B", "-W", "error", "-X", "utf8",
                    "tools/build_index.py", str(dest)], check=True)
```

[DeclIndex.lean](DeclIndex.lean) reads the compiled environment. Identify an entry by the triple `(project, module, declaration name)` so that generated helpers with the same name in different modules remain separate. Consult the original sources for proofs. Printed types can elide proof terms.

After regenerating the catalogue, run `python tools/build_search.py` to recreate [offline search](../catalog/search.html) from the research ledger, timeline and Lean catalogue. No network service is involved.

## Typesetting

Each document comes in Markdown, [XeLaTeX](../docs/tex/) and PDF. The [figures](../docs/figures/) are included. From the repository root, rebuild the two main articles as follows. Substitute other filenames for the companion documents.

```sh
cd docs/tex
tectonic --outdir .. paper.zh.tex
tectonic --outdir .. paper.en.tex
cd ../..
```

The Chinese sources look for SimSun, SimHei and Microsoft YaHei, with Noto Serif CJK SC and Noto Sans CJK SC as alternatives. Tectonic may need a network connection to obtain its TeX bundle on the first run.

- [figures.py](figures.py) generates the schematic and the Bessel plot. The production environment used Python 3.11, NumPy 2.4.1, SciPy 1.17.1 and Matplotlib 3.11.2. To regenerate the plots, run `python tools/figures.py` before typesetting the readers that use them.
- [worked_examples.py](worked_examples.py) starts with power series and repeats the examples on zeros, sampling, wall shifts, flux, radii and feedback. It uses the Python 3.11 standard library. Run `python -I -B -X utf8 -W error tools/worked_examples.py --n 9 --theta 45`. Change 9 to 10 to put the mirror partner exactly on the sampling grid.
- [plates.py](plates.py) generates the [fourteen pairs of diagrams](../docs/figures/README.md) and [plate-data.json](../docs/figures/plate-data.json). Use `python tools/plates.py --check` to repeat the numerical checks. The verify.py check above compares the existing figure files with their recorded digests. Omit `--check` to redraw, then recompile the readers that use the diagrams. Font choices are Microsoft YaHei for Chinese and DejaVu Sans for English. Fonts and plotting library versions can affect the file bytes.
- [reading-paths.json](reading-paths.json) gives a page in each of the three individual readers for each question. The volume build offsets them to the collected pages and checks the links in both directions. Revisit the target passages after changing pagination.
- [background-paths.json](background-paths.json) assigns all 129 reader pages to the 24 lessons. The volume build checks both directions of travel. The offline verifier checks the matching web anchors.
- [volumes.py](volumes.py) reads the twenty-two individual PDFs. With PyMuPDF 1.27.2.2 installed and Tectonic on PATH, run `python tools/volumes.py` in the repository root to rebuild the two collected volumes. The script checks bookmarks and links on the contents pages.
- Changing fonts, packaging tools or PDF timestamps can change the resulting bytes. Check the release files before rebuilding locally.
