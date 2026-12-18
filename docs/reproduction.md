# Reproducing repository release v1.0.1

Start at the repository root. Use Python 3.10 or later, with assertions enabled. On systems with separate Python commands, use `python3` for `python`. The calculation scripts require only the standard library. The Git checkout should use LF line endings as in [.gitattributes](../.gitattributes).

## File checks and finite proof

```sh
python -B scripts/verify_release.py
python -B scripts/verify_all.py
```

The first command checks the SHA-256 manifest, TeX inputs, PDF envelope, and the source inventory. The second launches each of the five programs afresh and compares its JSON output with the recorded data. With `--proof-only` it runs just the two programs needed to cross-check Section 7.

| File in `computations` | Method |
| --- | --- |
| [check_four.py](../computations/check_four.py) | Bounds logarithms by a rational series with a rigorous tail estimate. Maximizes row scores by dynamic programming. Enumerates regular matrices by rows, groups them by row and column permutations and clears row denominators. |
| [audit_four.py](../computations/audit_four.py) | Uses a different logarithm series, enumerates sorted rows, forms sums of permutation matrices and evaluates factorial weights directly. Imports no other proof program. |
| [check_three.py](../computations/check_three.py) | Tests single-edge bounds through margin 80 and the graph argument through margin 15. Also computes selected sums exactly. The paper argument for order three is independent of these tests. |
| [check_forest.py](../computations/check_forest.py) | Cross-checks coefficient ratios and matchings for small orders, with additional cases of constraints incident to a common vertex. |
| [check_recursions.py](../computations/check_recursions.py) | Checks the example in Section 8 and two auxiliary tests on distributions of ordered permutation decompositions. |

Each program writes its JSON to standard output. The comparison driver checks the six exceptional parameter pairs, divisors, matrix counts, orbit counts, least strict values and signs of the rounded bounds in Table 2. The proof in Section 7 explains why these finite tests cover the outstanding cases.

## Lean

The toolchain is Lean 4.33.1. The [Lake manifest](../lean/lake-manifest.json) fixes nine dependency revisions, including Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. With Git and elan installed, the initial setup may require downloading dependencies and their compiled caches.

```sh
cd lean
lake exe cache get
cd ..
python -B scripts/check_lean.py
```

The checker verifies the compiler version, the local source hashes and the Git revisions of the dependencies. It compiles the local modules in a fresh temporary directory, checks the list of axioms, compares seven theorem types in distinct environments and executes `leanchecker -v --fresh Audit`. The default Lake build excludes the independent comparison file.

With a prebuilt installation, `--lean-bin` selects a directory containing `lean` and `leanchecker`, `--mathlib` selects the Mathlib checkout and `--packages` selects the parent of the other package checkouts. The local verification used this configuration. The temporary directory can be placed under a shorter path with `--tmp`. A fresh replay can take several minutes and several gigabytes of memory. See [Lean coverage](lean-bridge.md) for the precise claims.

## Paper

```sh
python -B scripts/build_paper.py --engine tectonic
python -B scripts/package_arxiv.py
```

Tectonic can use a previously populated bundle with `--cached`. Alternatively use `--engine xelatex` with a TeX distribution supporting `amsart`, AMS mathematics, mathtools, geometry, microtype, TikZ, booktabs and hyperref. The script checks the last log and writes `build/ConstantMarginInequality.pdf`. The verified release used Tectonic and `SOURCE_DATE_EPOCH=1797552000`. A different engine or bundle can produce different bytes.

The packaging script writes `build/paper-source.zip` with `main.tex` at the archive root. It only builds and checks a local archive. No external submission is performed. The paper and archive remain subject to [NOTICE](../NOTICE).

## Public checks

The [workflow](../.github/workflows/verify.yml) checks hashes, reruns the finite proof and supplemental tests, and constructs the TeX archive. The Lean replay and PDF build are recorded separately in [verification](../verification/README.md).
