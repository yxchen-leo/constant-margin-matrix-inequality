# Verification record

Version 1.1.0 · [Manifest](manifest.json) · [SHA-256 inventory](SHA256SUMS) · [How to reproduce the checks](../docs/reproducibility.md)

| Check | Result |
| --- | --- |
| [Fresh build](lean.log) | 12 modules built from the pinned Lean and Mathlib sources with cached dependencies |
| Axiom audit | 64 declarations, each using only `Classical.choice`, `Quot.sound` and `propext` |
| Independent comparison | `Lake.Check` matched the 30 selected statements and their referenced definitions |
| Kernel replay | `leanchecker --from-export` accepted the solution with all audited declarations and their dependencies |
| [Finite computations](computations.log) | The recorded output agrees with the new run |
| [Manuscript](paper.log) | Tectonic compiled the manuscript from source and again from a fresh extraction |
| [Margins](../scripts/check_pdf.py) | All 18 pages passed the one-inch check, including running heads and page numbers |

The separate `Challenge.lean` file contains 30 deliberate placeholders. The solution imports none of them. The comparison used the public Lake libraries and Lean kernel on Windows. The optional Linux comparator has its own CI output. The [theorem map](../docs/theorem-map.md) describes the relation of the formal statements to the mathematics in the paper.

Run `python scripts/verify_release.py` to check the file inventory. The manifest covers the source files, PDF and logs. The checksum list also covers the manifest and excludes itself. Checksums establish file identity. They make no claim about mathematical novelty or peer review.

## Separate application of the earlier theorem

The table above concerns Lean 4.35.0. In a separate [Lean 4.33.1 verification](prior.json), the [translation](../docs/lean-bridge.md) of the earlier theorem by yukiiqwq245 was checked against the general rational question. The 46 upstream sources, the extracted statement and both local files compiled with the pinned dependencies. Both axiom reports used the three standard axioms. `leanchecker -v --fresh HKVAnswer` replayed the conclusion and its imports. This proof establishes the non-strict bound in all orders. It uses neither the independent 4.35.0 project nor the finite calculations.

## Two source archives

The release attachment `paper-source.zip` contains the TeX sources for the article. Its digest is `7ea91967481dc74d170693a1d89da755316912282b8cfd354dd1bae9a3a82fd0`.

Running `python scripts/package_arxiv.py --test` also includes the self-contained Lean project, the supplementary translation scripts and programs for Section 7 and the examples. It excludes the external theorem and catalogue source. The resulting `ConstantMarginInequality-arXiv.zip` has 53 files. Its SHA-256 is `5f17a36008724b07fe4beda6d34023238c3b046a9613909ddfe45062b35c5f22`.
