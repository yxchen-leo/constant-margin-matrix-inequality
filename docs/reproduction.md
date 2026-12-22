# Reproducing v1.2.0

Use a clean checkout with LF line endings, Git and Python 3.10 or later. Python scripts use the standard library. Run commands at the repository root unless they change directory. A short checkout path helps on Windows.

## Fast checks

```sh
python -B scripts/verify_all.py --quick
```

Run with Python assertions enabled. This checks the committed [file inventory](../verification/SHA256SUMS), compares the finite calculations with their expected output and creates a ZIP with the TeX and ancillary files. It runs neither Lean nor TeX. The checksums establish file identity relative to a trusted copy of this release.

## Proofs and replay in the self-contained project

Install [elan](https://github.com/leanprover/elan) and a C toolchain. This edition pins Lean 4.35.0 and [Mathlib 56a005855ea1](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). Use the committed [lock file](../lean/lake-manifest.json).

```sh
cd lean
lake exe cache get
lake build
cd ..
python -B scripts/check_lean.py
```

The Lake build covers the default proof and audit targets. The Python driver checks the pinned toolchain and Git revisions, then rebuilds the 35 local modules independently in temporary storage. For a prebuilt Mathlib checkout with its own matching packages, pass `--mathlib PATH` to the Python driver. Pass `--temp-dir PATH` to select an existing temporary parent. Allow space for the exports and the kernel replay.

1. [audit.json](../lean/audit.json) gives the import order. The proof modules may not import the independent specification. Only [Challenge](../lean/Challenge.lean) contains 42 deliberate placeholders.
2. [Audit](../lean/Audit.lean) and [check_axioms.py](../scripts/check_axioms.py) report the dependencies of all 185 audited declarations. The allowed axioms are `Classical.choice`, `Quot.sound` and `propext`.
3. [check_comparator.py](../scripts/check_comparator.py) exports the two environments separately. [CheckTypes](../scripts/CheckTypes.lean) calls Lake.Check to compare the 42 statements and their referenced definitions and check proof dependencies. The standalone checker imports neither set of answers. The [theorem map](theorem-map.md) explains the mathematical interpretation.
4. The driver runs `leanchecker --from-export` in a fresh kernel environment. On Linux with bubblewrap and user namespaces, add `--lake-comparator` for the additional Lake CLI check. The portable comparison and kernel replay run in both modes.

## Computations and paper

```sh
python -B scripts/check_computations.py
python -B scripts/verify_all.py --paper-only
python -B scripts/check_pdf.py
```

The [computations](../computations/README.md) cover the finite proof and three supplemental tests. For only the two order-four programs use `python -B scripts/verify_all.py --proof-only`. The paper build needs Tectonic or XeLaTeX with the packages in [macros.tex](../paper/macros.tex). Select `--engine xelatex` or use `--engine tectonic --cached` with an existing bundle cache. The margin test requires Poppler's `pdfinfo` and `pdftoppm`.

The combined paper check writes `build/ConstantMarginInequality.pdf` and `build/ConstantMarginInequality-arXiv.zip`, then recompiles from a fresh extraction. The archive has a top-level TeX article and an `anc/` directory of supporting software. The release attachment `paper-source.zip` contains just the TeX inputs. No script uploads files. The [distributed PDF](../output/pdf/ConstantMarginInequality.pdf) remains in place. Fonts, engine versions and timestamps may change PDF bytes.

With a TeX engine and Lean 4.35.0 installed, `python -B scripts/verify_all.py` performs the inventory, paper, examples, archive and proof checks. For edited sources use `--worktree` to skip the release inventory. The [GitHub workflow](../.github/workflows/verify.yml) separates the manuscript and Lean jobs.

## Reproducing the prior implication

The [other verification](lean-bridge.md) takes the earlier coefficient theorem as an external source. Its Lean 4.33.1 build runs separately from all checks above. The *scripts/prior* directory in the ancillary archive contains four application and translation files, the input hashes and a Python driver. Keep the sibling *lean* directory in the archive. The driver reuses 29 files there with three API name changes. The external proof and the catalogue statement are fetched separately by the reader. Only the self-contained project is part of the GitHub proof workflow.
