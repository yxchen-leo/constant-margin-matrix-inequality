# From the earlier coefficient theorem to MathOverflow 198423

The [original problem](https://mathoverflow.net/questions/198423) and [catalogue statement by @caprest](https://github.com/lefttosolve2/open-math-agents/blob/7a565c6b4cad04e0ae5bdeca9ca0a252ec228be6/statements/mo-198423.lean) ask for the same inequality. This page describes how to check the answer for every order. The [theorem map](theorem-map.md) records the 4.35.0 declarations and their scope.

## What is being compared

* The order k is positive. The integers M and N satisfy 0 < M < N, so N is positive. Both row and column sums of the nonnegative integer matrix B equal N.
* The sum is over nonnegative integer matrices A of margin M with A bounded entry by entry by B. Every entry is at most M. Thus `Fin (M+1)` includes the endpoint and encodes each admissible matrix exactly once. See `Margin.unique_matrix` and `Margin.legal_iff` in [MatrixBridge.lean](../lean/MatrixBridge.lean).
* The other entries of the row have sum M minus the chosen entry of A. Their sum in B is N minus the corresponding entry. This proves the bound between the two indices in the lower binomial coefficient, hence strict positivity of the denominator. A zero entry of B contributes the factor $1/\binom NM$ before normalization.
* The exponent $2k-k^2$ is an integer. It is 1 at order one, 0 at order two and negative at every larger order. In order one the single term is $\binom NM$. For the all-ones matrix of order two with M = 1 and N = 2 the two admissible terms each have weight 1. The comparison is strict in that example.

## Implication in all orders

The [earlier formalization by yukiiqwq245](https://github.com/yukiiqwq245/Math/tree/da72eb5945121186f9d72424a25da563e4517c8f/Conjecture28) proves [HKV.coefficientwise](https://github.com/yukiiqwq245/Math/blob/da72eb5945121186f9d72424a25da563e4517c8f/Conjecture28/HKV28/Conjecture28.lean#L17-L20) for splits into two margins. For a table B it bounds its factorial coefficient by the sum of the products of coefficients for all pairs of tables adding to B. This is an inequality for each exponent matrix. A comparison of numerical evaluations alone would not give the required implication.

In [MatrixBridge.lean](../lean/MatrixBridge.lean), `Margin.profileSum` proves the identity in (1.4) and `Margin.comparison` proves the equivalence over the rationals. In this edition the local proof in [AllMargins](../lean/AllMargins.lean) first proves $1\le Z$ by the finite model of Appendix A. This suffices for the rational problem, and the equivalence then gives the factorial coefficient inequality as well. No external proof repository is in the dependency graph.

[MatrixStatement](../lean/MatrixStatement.lean) keeps the catalogue definitions and proposition. It uses Lean module syntax and presents the question as `OMA.S_mo_198423.Target`. After removing just the module header, public import modifiers and section header, [check_lean.py](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/v1.3.0/scripts/check_lean.py) checks the SHA-256 of the pinned extraction, `2a86bff9815ee18d40a05be65c332872f36045d5fc70c6df562c794cdc5fb803`. The proof `verified_MO198423` in [ApplyDouble](../lean/ApplyDouble.lean) has type `OMA.S_mo_198423.Target`. It is also compared against the statement in [Challenge](../lean/Challenge.lean). The original target has no order cutoff and makes no assertion about equality.

## Independent proof in the stated ranges

For any input let $m=\min(M,N-M)$. [Independent](../lean/Independent.lean) gives the rational inequality, the normalized form, the coefficient comparison and their equality cases when either

* $1\le k\le4$, with no further restriction, or
* $k\ge4$ and some real $D$ between $3$ and $k$ bounds the number of positive entries in every row, with $m\ge\max(3,k/2,T(k,D))$ as in (1.2).

The proof reflects a split to the smaller margin. In order four, [HighRange](../lean/HighRange.lean) uses the threshold at $m\ge12$. For $m\le11$ the proof covers the entire range $N\ge8m$ analytically and uses exact inequalities for the remaining 396 pairs. [OrderFourCases](../lean/OrderFourCases.lean) combines the row and matrix cases, including the six exceptions. There is no hypothesis about a numerical table in the result. [TiltOne](../lean/TiltOne.lean) and [TiltTranspose](../lean/TiltTranspose.lean) prove the support criterion of Theorem 9.3 in arbitrary order without a margin cutoff.

These results and the direct Bethe estimates do not import the general comparison. The source inventory checks this separation on every rebuild.

## Where the unrestricted proof enters

Appendix A follows the earlier argument of yukiiqwq245. Its proof in this project uses only Mathlib, the local stability lemmas and finite counting.

1. [Channel](../lean/Channel.lean) and [PortIdentity](../lean/PortIdentity.lean) describe the paired bits. [PortMinors](../lean/PortMinors.lean) and [ExchangeSign](../lean/ExchangeSign.lean) bound the effect of exchanging a single edge between two identical covers.
2. [Influence](../lean/Influence.lean), [ShellBound](../lean/ShellBound.lean) and [Patches](../lean/Patches.lean) control logarithmic derivatives by local agreement. [UpperCover](../lean/UpperCover.lean) combines separated exchanges with a bound on short walks. [CoverWeights](../lean/CoverWeights.lean) controls the frequency of short bypasses in the weighted average.
3. [CentralType](../lean/CentralType.lean), [PortAverage](../lean/PortAverage.lean) and [GroupedLower](../lean/GroupedLower.lean) supply the complementary lower bound, compare the two constructions and pass to the matching endpoint.
4. [QuotaTrim](../lean/QuotaTrim.lean) establishes stability after reducing the group sizes. [LiveStates](../lean/LiveStates.lean) and [CountRange](../lean/CountRange.lean) give the attainable counts. [AllMargins](../lean/AllMargins.lean) verifies the hypotheses, shifts the counts and identifies the final sum with $Z$. This is the input to `Margin.Cross.weak_all_orders`.

## What the switch adds

[CrossRange](../lean/CrossRange.lean) gives the exact interval of attainable counts at a prescribed cell. Switching the cell between two copies loses exactly the ordered pairs that disagree there. At a mixed entry, two such terms already give the loss in (10.2).

* [CrossLoss](../lean/CrossLoss.lean) and [CrossDouble](../lean/CrossDouble.lean) establish this estimate without the unrestricted comparison. [CrossEquality](../lean/CrossEquality.lean) records implications with an explicit hypothesis at doubled order.
* [ApplyDouble](../lean/ApplyDouble.lean) proves that hypothesis via `doubled_checked`. The three results at positions 40–42 in [comparator.json](../lean/comparator.json) now require only the matrix or evaluation hypotheses. The squared gap in the original normalization is `Margin.Cross.quantitative_all_orders`.
* [LiftAverage](../lean/LiftAverage.lean) proves the permutation-lift expectation formula. [ExpectedLift](../lean/ExpectedLift.lean) deduces the product and equality criterion in every order. [BetheMaximum](../lean/BetheMaximum.lean) and [DegreeLifts](../lean/DegreeLifts.lean) independently identify the limit and every positive-tail infimum with the variational maximum, including the zero case.

Exchanging one cell doubles the order and preserves the margins. The dilation in Section 8 doubles the margins at fixed order. [DoubledCycle](../lean/DoubledCycle.lean) refutes a proposed comparison for one group of summands. The example makes no assertion about the sign of the full difference under dilation. None of the main results assumes that comparison.

## Reproduction and earlier versions

Start at the project root, or in `anc/` after extracting the manuscript source archive.

```sh
(cd lean && lake exe cache get && lake build)
python -B scripts/check_lean.py --jobs 2
```

The [older driver](https://github.com/yxchen-leo/constant-margin-matrix-inequality/tree/v1.2.0/scripts/prior) and [historical report](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/v1.2.0/verification/prior.json) remain at tag `v1.2.0`. That check used the external proof sources under Lean 4.33.1. Version 1.3.0 needs only the dependencies pinned in [lake-manifest.json](../lean/lake-manifest.json).
