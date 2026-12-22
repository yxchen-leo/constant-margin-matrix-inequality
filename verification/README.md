# Verification record

Version 1.2.0 · [Manifest](manifest.json) · [SHA-256 inventory](SHA256SUMS) · [How to reproduce the checks](../docs/reproducibility.md)

| Check | Result |
| --- | --- |
| [Fresh build](lean.log) | 35 modules built from the pinned Lean and Mathlib sources with cached dependencies |
| Axiom audit | 185 declarations, 183 using all three allowed axioms and two using only `propext`. The allowed axioms are `Classical.choice`, `Quot.sound` and `propext` |
| Independent comparison | `Lake.Check` matched the 42 selected statements and their referenced definitions |
| Kernel replay | `leanchecker --from-export` accepted the solution with all audited declarations and their dependencies |
| [Finite computations](computations.log) | The recorded output agrees with the new run |
| [Manuscript](paper.log) | Tectonic compiled the manuscript from source and again from a fresh extraction |
| [Margins](../scripts/check_pdf.py) | All 22 pages passed the one-inch check, including running heads and page numbers |

The separate `Challenge.lean` file contains 42 deliberate placeholders. The solution imports none of them. The comparison used the public Lake libraries and Lean kernel on Windows. The optional Linux comparator has its own CI output. The [theorem map](../docs/theorem-map.md) describes the relation of the formal statements to the mathematics in the paper.

Run `python scripts/verify_release.py` to check the file inventory. The manifest covers the source files, PDF and logs. The checksum list also covers the manifest and excludes itself. Checksums establish file identity. They make no claim about mathematical novelty or peer review.

## Separate application of the earlier theorem

The [separate check](prior.json) compiles 80 modules in Lean 4.33.1. These are 46 pinned upstream files, the extracted catalogue statement, two translation files, 29 local modules adapted by three name changes and two applications. All 11 axiom reports list the three standard axioms. `leanchecker -v --fresh ExpectedLift` replayed the conclusion and its dependencies. The [reproduction guide](../docs/lean-bridge.md) explains how the earlier theorem by yukiiqwq245 supplies the non-strict comparison in doubled order. The application proves the all-order gap, the equality criterion for expected lift permanents and the root limit as the infimum of any positive tail.

## Two source archives

The release attachment `paper-source.zip` contains the TeX sources for the article. Its SHA-256 is `261e70d96c04dd45c6989034d6c1bcd3f67594a282c9bad26bd5ce01db5fc203`.

Running `python scripts/package_arxiv.py --test` builds the combined manuscript and software archive, including the translation driver and local application files. External proofs and the catalogue source are separate inputs. The resulting `ConstantMarginInequality-arXiv.zip` has 80 files. Its SHA-256 is `fce7ad1bf5853be29d5e39033dc7199c0f2574450e64a4c3442244f99eef9c67`.
