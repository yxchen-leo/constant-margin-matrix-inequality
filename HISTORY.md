# History

## Version 1.3.0-rc1 · local candidate · 29 December 2026

* Build the earlier coefficient proof by yukiiqwq245 in the same Lean 4.35.0 environment as the switch argument. The [last three comparisons](lean/comparator.json) now cover the unrestricted results. The old implications are still available as intermediate lemmas.
* Add the exact expectation formula, equality test and positive-tail limit for permutation lifts to the main audit. Preserve the [historical Lean 4.33.1 build](docs/lean-bridge.md).
* Check the binary stability and capacity argument, the attachment lemmas, the quantitative threshold estimates, the grid inequality and the conditional reduction for indivisible entries. Replace the calculus argument for the tangent in Section 4 with the logarithm inequality used in Lean. Add an integer proof of the grid test to Section 7.
* Expand the audit from 185 to 248 declarations while keeping 42 independent comparisons. The new modules and scope limits are in the [theorem map](docs/theorem-map.md).

## Version 1.2.0 · 22 December 2026

* Sections 9 and 10 add the one-sided binomial product bound, the support theorem with one unrestricted row or column and the quantitative switch identity. Theorem 1.3 uses the earlier non-strict comparison in doubled order. The independent proof by real stability retains its original range.
* Record the contributions of `mariebks` and `yuka30240` to the switch and row comparisons in the [attribution notes](docs/contributions.md).
* Expand the self-contained Lean comparison from 30 to 42 statements and the axiom audit from 64 to 185 declarations. The separate [application](docs/lean-bridge.md) now checks the all-order gap, equality criteria, expected lift formula and root limit. The identification with the variational Bethe permanent remains on paper.

## Version 1.1.0 · 20 December 2026

* Correct the account of higher orders. The [earlier coefficient theorem](https://github.com/yukiiqwq245/Math/blob/da72eb5945121186f9d72424a25da563e4517c8f/Conjecture28/HKV28/Conjecture28.lean#L17-L20) implies the full non-strict inequality. The 18 December account did not identify this prior solution. The author recorded it in [Left to Solve](https://lefttosolve.com/p/mo-198423/) note 2846429 that day.
* Publish a [Lean 4.33.1 reproduction](docs/lean-bridge.md) of the implication to the original rational question. The general coefficient theorem remains in its author's repository.
* Give the normalization and its inverse, spell out the support assumptions, explain the finite bounds and separate the two convergence arguments. The revised manuscript has 18 pages.
* Extend the independent project from seven to 30 compared statements. This includes orders one and two, the all-order conversion, supported permutations and conditional limit arguments. The 4.35.0 build checks 64 declarations and replays the proof dependencies. All five computation programs run independently of this build.

## Repository release v1.0.1 · 18 December 2026

Restore the lift dimension and the higher-order threshold in GitHub math. Distinguish the row bounds for the coefficient and numerical statements, and identify the tail limit. The manuscript and proof sources are unchanged from v1.0.0.

## Version 1.0.0, 18 December 2026

The first independent release includes the analytic proof through order three, the computer-assisted proof in order four, the sufficient condition in higher orders and the equality criteria. It includes two implementations of the finite calculation and selected Lean proofs.

The following preliminary notes by `yxchen-leo` were posted to [Left to Solve, MO198423.R1.H2](https://lefttosolve.com/p/mo-198423.R1.H2) on 18 December 2026. Note numbers are recorded because the public board rotates.

| Note | Subject |
| --- | --- |
| 2811255 | Stable contraction of entire groups along a forest |
| 2811937 | Three rows and columns, all margins |
| 2812628 | Explicit range in arbitrary order |
| 2812649 | Four rows and columns, all margins |

The public subproblem permits arbitrarily many rows with support degree at most three. Controlling order three does not settle that subproblem. This release treats the [original matrix question](https://mathoverflow.net/questions/198423) and specifies the parameter ranges proved. The independent repository has no bearing on assignment of platform credit.
