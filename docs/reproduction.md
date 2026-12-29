# Reproducing the 1.3.0 release

Use a clean checkout with LF line endings, Git and Python 3.10 or later. Python scripts use the standard library. Run commands at the repository root unless they change directory. A short checkout path helps on Windows.

## Fast checks

```sh
python -B scripts/verify_all.py --quick
```

Run with Python assertions enabled. This checks the committed [file inventory](../verification/SHA256SUMS), compares the finite calculations with their expected output and creates a ZIP with the TeX and ancillary files. It runs neither Lean nor TeX. The checksums establish file identity relative to a trusted copy of this release.

## Proofs and replay in the unified project

Install [elan](https://github.com/leanprover/elan) and a C toolchain. This edition pins Lean 4.35.0 and [Mathlib 56a005855ea1](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). Use the committed [lock file](../lean/lake-manifest.json).

```sh
cd lean
lake exe cache get
lake build
cd ..
python -B scripts/check_lean.py --jobs 2
```

The Lake build covers the proof, statement and audit targets. The only expected warnings are the deliberate placeholders in the statement file. The Python driver checks the pinned toolchain and Git revisions, then rebuilds the 130 modules (128 in the solution graph, Challenge and Audit) independently in temporary storage. For a prebuilt Mathlib checkout with its own matching packages, pass `--mathlib PATH` to the Python driver. Pass `--temp-dir PATH` to select an existing temporary parent. Use `--jobs 2` to overlap independent Lean processes. The default is serial. Allow space for exports and kernel replay. For offline use, install the pinned Lean toolchain and cache Mathlib and all the locked Git dependencies first. The [source guide](lean-bridge.md) describes the local implementation of the earlier proof.

1. [audit.json](../lean/audit.json) gives the import order. The proof modules may not import the independent specification. Only [Challenge](../lean/Challenge.lean) contains 100 deliberate placeholders.
2. [Audit](../lean/Audit.lean) and [check_axioms.py](../scripts/check_axioms.py) report the dependencies of all 1,162 audited declarations. The allowed axioms are `Classical.choice`, `Quot.sound` and `propext`.
3. [check_comparator.py](../scripts/check_comparator.py) exports the two environments separately. [CheckTypes](../scripts/CheckTypes.lean) calls Lake.Check to compare the 100 statements and their referenced definitions and check proof dependencies. The standalone checker imports neither set of answers. The [theorem map](theorem-map.md) explains the mathematical interpretation.
4. The driver runs `leanchecker --from-export` in a fresh kernel environment. On Linux with bubblewrap and user namespaces, add `--lake-comparator` for the additional Lake CLI check. The portable comparison and kernel replay run in both modes.

## Computations and paper

```sh
python -B scripts/check_computations.py
python -B scripts/verify_all.py --paper-only
python -B scripts/check_pdf.py
```

The [computations](../computations/README.md) cover the finite proof and three supplemental tests. For the two order-four calculations and both proof data checks use `python -B scripts/verify_all.py --proof-only`. The paper build needs Tectonic or XeLaTeX with the packages in [macros.tex](../paper/macros.tex). Select `--engine xelatex` or use `--engine tectonic --cached` with an existing bundle cache. The margin test requires Poppler's `pdfinfo` and `pdftoppm`.

The combined paper check writes `build/ConstantMarginInequality.pdf` and `build/ConstantMarginInequality-arXiv.zip`, then recompiles from a fresh extraction. The archive has a top-level TeX article and an `anc/` directory of supporting software. No script uploads files. The archive is published as `paper-source.zip`. After extraction, `anc/` includes the complete proof project. Run `(cd lean && lake exe cache get)`, `python -B scripts/check_lean.py` and `python -B scripts/check_computations.py` there to check the ancillary files. The [distributed PDF](../output/pdf/ConstantMarginInequality.pdf) remains in place. Fonts, engine versions and timestamps may change PDF bytes.

With a TeX engine and Lean 4.35.0 installed, `python -B scripts/verify_all.py` performs the inventory, paper, examples, archive and proof checks. For edited sources use `--worktree` to skip the release inventory. The [GitHub workflow](../.github/workflows/verify.yml) separates the manuscript and Lean jobs.

## Historical build

The [legacy reproduction](lean-bridge.md) uses Lean 4.33.1 and the original external inputs. It is optional. The GitHub proof job uses the unified 4.35.0 project. Its only external Lean inputs are the pinned toolchain and Lake dependencies.
