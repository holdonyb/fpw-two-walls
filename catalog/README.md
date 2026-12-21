# Results, lemmas and research branches

[中文](README.zh.md) · [Home](../README.md) · [Proof guide](../docs/proof.en.md) · [Research history](../docs/history.en.md)

[Timeline of 803 research topics](timeline/README.md) · [Evidence and classifications](records/README.md)

## Offline search

[Download the repository](https://github.com/holdonyb/fpw-two-walls/archive/refs/heads/main.zip), extract it and open [catalog/search.html](search.html) in a modern browser. GitHub's source preview does not run the search. The index is embedded in the HTML file and queries stay local. Local links follow the extracted directory tree. Separate GitHub links include source lines when available. Switch languages, try T1717, PI525, critical bandwidth or FPW.refutation, then follow direct and reverse references.

The 9,780 entries include declarations from the Lean library, research records, side questions and timeline titles. A name can occur in multiple modules. Historical claims include refuted proposals. The theorem filter excludes definitions and other non-theorem entries but retains compiler-generated theorems. Check module and status labels when interpreting a result.

## Machine-checked declarations

| Project | Modules | Entries | Theorem entries | Distinct display names |
|---|---:|---:|---:|---:|
| [Primary](lean/primary.en.md) | 164 | 7,194 | 5,841 | 7,173 |

Select a module name for source, or a count for its full inventory. The `type` field is Lean's rendering of the type and can elide proof terms. The `uses` field lists direct references within the project. A zero `line` means there is no reliable unique source location. Use project, module and name together. Generated helpers can share display names. The entry count includes compiler-generated declarations.

The [full table](lean/primary.jsonl) is available offline in UTF-8 JSON Lines. It covers declarations in the proof library. For extra check files see [real-plane comparison](../lean/README.md).

## Claims made during the research

The [full ledger](records.json) contains 1,725 main records with dependencies, 201 input reference identifiers and 58 [side questions](records/questions.md). The original mathematical statement appears alongside a translation for lookup. Follow direct references to earlier records. Words such as “above” in short statements refer to the corresponding stage of the work. Input identifiers and PI numbers provide provenance. This edition does not distribute every intermediate draft, private correspondence or raw run log.

### Starting points

- [T0074–T0076](records/02.md#t0074) list the original crossing-wall, shell nonmembership and uniqueness claims. The `open` label describes the historical affirmative route. The separately recorded refutation defeats the last two universal claims.
- [T1706–T1714](records/35.md#t1706) cover finite ambiguity, backflow and one-sided criteria. See the [seven notes](../docs/notes.en.md).
- [T1715–T1717](records/35.md#t1715) cover the [counterexample](../docs/paper.en.md). [T1718–T1720](records/35.md#t1718) cover the [supplement](../docs/supplement.en.md).
- [T1721–T1723](records/35.md#t1721) identify formalized conclusions and their endpoints. T1724 and T1725 are historical references to a separate cross-check. Only one proof library is distributed.

The historical table retains 1,657 `author-proof` entries, 64 `conditional-author-proof` entries, one `inherited-author-proof` entry and three `open` entries. The first three labels record contemporary decisions on scoped arguments, conditional arguments and inherited arguments, respectively. They do not confer independent peer review or Lean verification. Check source statements, hypotheses and dependencies when using a claim. Side questions include refuted proposals.

[All parts](records/README.md) · [First](records/01.md) · [Last](records/35.md) · [Side questions](records/questions.md)

## Offline search

Run from the repository root with the Python standard library. The flag `--deps` includes direct references. Results preserve evidence categories. Use `--type` to search the Lean types as well.

```sh
python -I -B -X utf8 tools/find.py T1717 --deps
python -I -B -X utf8 tools/find.py PI525 --from history --exact
python -I -B -X utf8 tools/find.py FPW.refutation --exact --deps
python -I -B -X utf8 tools/find.py farFieldMap --from primary --type
```
