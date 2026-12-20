# A coefficient inequality for finite-cover Bethe permanents

**Chen Yanxi** · Lean 4.35.0 · [Release v1.1.0](https://github.com/yxchen-leo/constant-margin-matrix-inequality/releases/tag/v1.1.0) · [Manuscript](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/0b0878534c36618a730a396617ab3b16559bcd0f/output/pdf/ConstantMarginInequality.pdf) · [Complete development](https://github.com/yxchen-leo/constant-margin-matrix-inequality/tree/0b0878534c36618a730a396617ab3b16559bcd0f)

[Statement file](lean/Challenge.lean) · [Solutions](lean/Solution.lean) · [Comparator](lean/comparator.json) · [Metadata](formalization.yaml) · [Paper correspondence](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/0b0878534c36618a730a396617ab3b16559bcd0f/docs/theorem-map.md)

For finite-cover Bethe permanents, the Lean project proves a coefficient reformulation in all orders and the sharp bound, including equality, in orders one and two. Further results include decomposition into permutations, the transfer to numerical matrices under coefficient hypotheses, and convergence given the stated analytic inputs.

The unrestricted non-strict inequality follows from [an earlier theorem of yukiiqwq245](https://github.com/yukiiqwq245/Math/blob/da72eb5945121186f9d72424a25da563e4517c8f/Conjecture28/HKV28/Conjecture28.lean#L17-L20). The [separate application to the catalogue problem](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/0b0878534c36618a730a396617ab3b16559bcd0f/docs/lean-bridge.md) belongs to the linked release. Neither that proof nor the order-four computation is part of this submission.

## Compared statements

- `MatchingSlot.contract`. Lemma 2.2. The capacity estimate from a scalar lower bound and AD ≤ BC, including zeros.
- `ForestCharge.component`. Lemma 4.1. Sum of 2x − x² on one component given size and mass bounds.
- `ForestCharge.residual`. Equation (4.1) from the prefix bounds for decreasing weights with nonnegative final value.
- `ForestCharge.four_rows`. Equation (6.1) by summing the four omitted-row bounds.
- `ForestCharge.curvature`. Section 6. Positivity of the final lower bound on the second derivative for r ≤ m, t > 0 and l ≤ 7/10.
- `CoverMass.profile`. Equation (1.4) for one summand on a finite index type under the complementary bounds.
- `TailLimit.log_limit`. Corollary 1.2. Limit of log P(n) divided by n, given the exponential lower bound and the product comparison on a tail.
- `Margin.positiveDenom`. Equation (1.1). Every denominator in an admissible summand is positive.
- `Margin.symmetric`. Complementation preserves the unnormalized sum in (1.1).
- `Margin.profileSum`. Equation (1.4). The normalized rational sum equals convolution divided by the coefficient.
- `Margin.comparison`. Equivalence of the unnormalized problem and comparison of the coefficients, using integer exponents.
- `Margin.unique_matrix`. Each admissible matrix has exactly one bounded encoding.
- `Margin.expansion`. Equation (1.4). Product of the two finite evaluations as a sum with convolution coefficients.
- `Margin.pointwise`. Section 8. Product inequality at a nonnegative matrix from the rational bounds on its support.
- `Margin.perm_equality`. Theorem 1.1. Equality for every scaled permutation in any order.
- `Margin.totalTwo`. Section 5. Exact order-two sum of one plus the minimum of M, N−M, b and N−b.
- `Margin.orderTwo`. Section 5. Order-two bound with equality exactly at b = 0 or b = N.
- `Margin.smallOrders`. Theorem 1.1(1). Rational catalogue inequality with the additional restriction k ≤ 2.
- `Margin.numericalSmall`. Corollary 8.1. Numerical product inequality in orders one and two.
- `Margin.decompose`. Section 7. Decomposition of an integer matrix of common margin n into n supported permutation matrices.
- `Margin.zero_eval`. Section 8. All positive degrees vanish in the absence of a supported perfect matching.
- `Margin.evaluated_sharp`. Corollary 8.1. Product comparison and its equality criterion from the sharp coefficient hypotheses on the support.
- `Margin.sharpSmall`. Theorem 1.1(1). Sharp coefficient statement on the support for k = 1 or 2.
- `Margin.evaluated_small`. Corollary 8.1 with the equality criterion unconditionally for k = 1 or 2 and nonnegative matrices.
- `Margin.scaled_coeff`. Section 8. Every scaled permutation has coefficient one.
- `Margin.matching_bound`. Section 8. Exponential lower bound from any one permutation in a nonnegative matrix.
- `Margin.positive_iff`. At any positive margin the evaluation at a nonnegative matrix is positive exactly when there is a supported perfect matching.
- `Margin.from_coefficients`. Corollary 1.2. Convergence to the infimum from index L given all supported comparisons with both indices at least L.
- `Margin.limit_small`. Corollary 1.2. Convergence to the infimum of any positive tail for nonnegative matrices in orders one and two.
- `Margin.from_limsup`. Corollary 1.2. Convergence and every tail infimum from a global lower bound, eventual upper boundedness and a limsup equal to that lower bound.

The project in lean/ proves the catalogue inequality unconditionally for k at most two. It has no proof of the stability argument for larger k, the finite calculation or the variational formula. A separate Lean 4.33.1 script in the source release applies the earlier HKV.coefficientwise theorem by yukiiqwq245 to prove the full non-strict catalogue statement. It is outside this project and the comparison file. The paper gives an alternative argument with equality criteria in specified ranges.

## Verification

The only allowed axioms are `Classical.choice`, `Quot.sound` and `propext`. The independent statement file imports no proof modules. Its 30 placeholders specify the questions. The solution supplies the proofs. The configuration, sources of the proofs and pinned dependencies are identical to those in the linked release.

From the repository root, with Git and elan installed, run the following commands. The final command uses Linux with bubblewrap and user namespaces enabled.

```sh
cd lean
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

For additional axiom reports and portable replay, use the [verification instructions](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/0b0878534c36618a730a396617ab3b16559bcd0f/docs/reproducibility.md) in the source release. The [workflow](.github/workflows/palomar.yml) calls the full Palomar mechanical preflight.

## Authorship and use

Chen Yanxi is the author and maintainer. OpenAI Codex assisted extensively in research, proof development, writing and validation. [Contributions](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/0b0878534c36618a730a396617ab3b16559bcd0f/docs/contributions.md) and [formalization.yaml](formalization.yaml) record the sources, earlier results and model attribution. Independent peer review is unconfirmed and priority is unknown.

The contents of this branch are distributed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for attribution. The manuscript retains its separate copyright.
