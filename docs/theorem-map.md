# Theorem map

[Manuscript](../output/pdf/ConstantMarginInequality.pdf) · [Lean project](../lean/README.md) · [Machine-readable map](../formalization.yaml)

The Lean 4.35.0 project proves the conversion between the rational inequality and the coefficient inequality in all orders, the inequality with equality criteria in orders one and two, the transfer to numerical matrices under coefficient hypotheses, and convergence results with explicit inputs. It also verifies several scalar steps in the independent proof.

## Independently stated results

[Challenge.lean](../lean/Challenge.lean) imports Mathlib only. [Solution.lean](../lean/Solution.lean) imports the proofs in a separate environment. The [configuration](../lean/comparator.json) compares the types and referenced definitions of these 30 results.

| Statement or proof step | Lean module | Declaration |
| --- | --- | --- |
| Lemma 2.2. The capacity estimate from a scalar lower bound and AD ≤ BC, including zeros | [MatchingSlot](../lean/MatchingSlot.lean) | `MatchingSlot.contract` |
| Lemma 4.1. Sum of 2x − x² on one component given size and mass bounds | [ForestCharge](../lean/ForestCharge.lean) | `ForestCharge.component` |
| Equation (4.1) from the prefix bounds for decreasing weights with nonnegative final value | [ForestCharge](../lean/ForestCharge.lean) | `ForestCharge.residual` |
| Equation (6.1) by summing the four omitted-row bounds | [ForestCharge](../lean/ForestCharge.lean) | `ForestCharge.four_rows` |
| Section 6. Positivity of the final lower bound on the second derivative for r ≤ m, t > 0 and l ≤ 7/10 | [ForestCharge](../lean/ForestCharge.lean) | `ForestCharge.curvature` |
| Equation (1.4) for one summand on a finite index type under the complementary bounds | [CoverMass](../lean/CoverMass.lean) | `CoverMass.profile` |
| Corollary 1.2. Limit of log P(n) divided by n, given the exponential lower bound and the product comparison on a tail | [TailLimit](../lean/TailLimit.lean) | `TailLimit.log_limit` |
| Equation (1.1). Every denominator in an admissible summand is positive | [MatrixBridge](../lean/MatrixBridge.lean) | `Margin.positiveDenom` |
| Complementation preserves the unnormalized sum in (1.1) | [MatrixBridge](../lean/MatrixBridge.lean) | `Margin.symmetric` |
| Equation (1.4). The normalized rational sum equals convolution divided by the coefficient | [MatrixBridge](../lean/MatrixBridge.lean) | `Margin.profileSum` |
| Equivalence of the unnormalized problem and comparison of the coefficients, using integer exponents | [MatrixBridge](../lean/MatrixBridge.lean) | `Margin.comparison` |
| Each admissible matrix has exactly one bounded encoding | [MatrixBridge](../lean/MatrixBridge.lean) | `Margin.unique_matrix` |
| Equation (1.4). Product of the two finite evaluations as a sum with convolution coefficients | [MatrixBridge](../lean/MatrixBridge.lean) | `Margin.expansion` |
| Section 8. Product inequality at a nonnegative matrix from the rational bounds on its support | [MatrixBridge](../lean/MatrixBridge.lean) | `Margin.pointwise` |
| Theorem 1.1. Equality for every scaled permutation in any order | [SmallOrders](../lean/SmallOrders.lean) | `Margin.perm_equality` |
| Section 5. Exact order-two sum of one plus the minimum of M, N−M, b and N−b | [SmallOrders](../lean/SmallOrders.lean) | `Margin.totalTwo` |
| Section 5. Order-two bound with equality exactly at b = 0 or b = N | [SmallOrders](../lean/SmallOrders.lean) | `Margin.orderTwo` |
| Theorem 1.1(1). Rational catalogue inequality with the additional restriction k ≤ 2 | [SmallOrders](../lean/SmallOrders.lean) | `Margin.smallOrders` |
| Corollary 8.1. Numerical product inequality in orders one and two | [SmallOrders](../lean/SmallOrders.lean) | `Margin.numericalSmall` |
| Section 7. Decomposition of an integer matrix of common margin n into n supported permutation matrices | [Support](../lean/Support.lean) | `Margin.decompose` |
| Section 8. All positive degrees vanish in the absence of a supported perfect matching | [Support](../lean/Support.lean) | `Margin.zero_eval` |
| Corollary 8.1. Product comparison and its equality criterion from the sharp coefficient hypotheses on the support | [Support](../lean/Support.lean) | `Margin.evaluated_sharp` |
| Theorem 1.1(1). Sharp coefficient statement on the support for k = 1 or 2 | [Support](../lean/Support.lean) | `Margin.sharpSmall` |
| Corollary 8.1 with the equality criterion unconditionally for k = 1 or 2 and nonnegative matrices | [Support](../lean/Support.lean) | `Margin.evaluated_small` |
| Section 8. Every scaled permutation has coefficient one | [Support](../lean/Support.lean) | `Margin.scaled_coeff` |
| Section 8. Exponential lower bound from any one permutation in a nonnegative matrix | [Support](../lean/Support.lean) | `Margin.matching_bound` |
| At any positive margin the evaluation at a nonnegative matrix is positive exactly when there is a supported perfect matching | [Support](../lean/Support.lean) | `Margin.positive_iff` |
| Corollary 1.2. Convergence to the infimum from index L given all supported comparisons with both indices at least L | [CoverLimit](../lean/CoverLimit.lean) | `Margin.from_coefficients` |
| Corollary 1.2. Convergence to the infimum of any positive tail for nonnegative matrices in orders one and two | [CoverLimit](../lean/CoverLimit.lean) | `Margin.limit_small` |
| Corollary 1.2. Convergence and every tail infimum from a global lower bound, eventual upper boundedness and a limsup equal to that lower bound | [CoverLimit](../lean/CoverLimit.lean) | `Margin.from_limsup` |

## Further declarations

The [audit](../lean/audit.json) also checks the axioms and replays the dependencies of the following 34 results. They have no separate specification in the comparison file.

| Statement or proof step | Lean module | Declaration |
| --- | --- | --- |
| Scalar determinant inequality after multiplication by nonnegative variables | [MatchingSlot](../lean/MatchingSlot.lean) | `MatchingSlot.slotRayleigh` |
| Weighted quadratic inequality for complementary positive weights | [MatchingSlot](../lean/MatchingSlot.lean) | `MatchingSlot.slotYoung` |
| Lemma 2.2. Positive test point when A, B and C are positive and AD ≤ BC | [MatchingSlot](../lean/MatchingSlot.lean) | `MatchingSlot.witness` |
| Tangent estimate when the two vertex sets have equal size | [ForestCharge](../lean/ForestCharge.lean) | `ForestCharge.square_sum` |
| Summation by parts for a decreasing sequence and nonnegative prefix sums | [ForestCharge](../lean/ForestCharge.lean) | `ForestCharge.abel_bound` |
| Convert prefix dominance to weighted dominance | [ForestCharge](../lean/ForestCharge.lean) | `ForestCharge.prefix_gain` |
| Rational factorial expression for a binomial coefficient | [CoverMass](../lean/CoverMass.lean) | `CoverMass.choose_value` |
| Quotient of factorials at a single position | [CoverMass](../lean/CoverMass.lean) | `CoverMass.edge` |
| Linear upper estimate from eventual subadditivity | [TailLimit](../lean/TailLimit.lean) | `TailLimit.linear_bound` |
| Convergence of a normalized eventually subadditive sequence with a lower bound | [TailLimit](../lean/TailLimit.lean) | `TailLimit.tail_limit` |
| The filter imposes exactly the margin and domination constraints | [MatrixBridge](../lean/MatrixBridge.lean) | `Margin.legal_iff` |
| Each entry is bounded by the common margin | [MatrixBridge](../lean/MatrixBridge.lean) | `Margin.bound` |
| The entrywise difference has the complementary margin | [MatrixBridge](../lean/MatrixBridge.lean) | `Margin.complement` |
| The lower binomial index is bounded by the upper one at each position | [MatrixBridge](../lean/MatrixBridge.lean) | `Margin.room` |
| Strict positivity of the factorial coefficient | [MatrixBridge](../lean/MatrixBridge.lean) | `Margin.coeff_pos` |
| Specialize the single-summand identity to matrices | [MatrixBridge](../lean/MatrixBridge.lean) | `Margin.ratio` |
| The finite set of exponent matrices consists exactly of those with the prescribed margins | [MatrixBridge](../lean/MatrixBridge.lean) | `Margin.mem_matrices` |
| Addition of exponent matrices adds the margins | [MatrixBridge](../lean/MatrixBridge.lean) | `Margin.combine_mem` |
| Sum over pairs by the total matrix and the first summand | [MatrixBridge](../lean/MatrixBridge.lean) | `Margin.regroup` |
| Common margins of a scaled permutation | [SmallOrders](../lean/SmallOrders.lean) | `Margin.scaled_mem` |
| Only one submatrix of the prescribed margin in a scaled permutation | [SmallOrders](../lean/SmallOrders.lean) | `Margin.scaled_only` |
| Every matrix of order one and margin n is n times the identity | [SmallOrders](../lean/SmallOrders.lean) | `Margin.one_scaled` |
| Section 5. Exact unnormalized value in order one | [SmallOrders](../lean/SmallOrders.lean) | `Margin.one_eq` |
| All four entries in order two in terms of the first | [SmallOrders](../lean/SmallOrders.lean) | `Margin.entries_two` |
| Every admissible summand has weight one in order two | [SmallOrders](../lean/SmallOrders.lean) | `Margin.weightTwo` |
| Number of admissible first entries in order two | [SmallOrders](../lean/SmallOrders.lean) | `Margin.twoCount` |
| Hall inequality from the positive common margin | [Support](../lean/Support.lean) | `Margin.hall` |
| A matrix of positive margin supports a permutation | [Support](../lean/Support.lean) | `Margin.has_match` |
| A nonzero monomial uses only nonzero entries | [Support](../lean/Support.lean) | `Margin.mono_ne` |
| Monomial at a scaled permutation as a power of the matching product | [Support](../lean/Support.lean) | `Margin.mono_scaled` |
| At positive margin a supported exponent matrix with only one available matching is a scaled permutation | [Support](../lean/Support.lean) | `Margin.scaled_of_unique` |
| Equality of coefficients in the language of the rational sum | [Support](../lean/Support.lean) | `Margin.coef_equal` |
| A lower bound attained in the limit is the infimum of each positive tail | [CoverLimit](../lean/CoverLimit.lean) | `Margin.tail_inf` |
| Rewrite the positive evaluation root using its logarithm | [CoverLimit](../lean/CoverLimit.lean) | `Margin.degree_exp` |

## Manuscript arguments outside the comparison

| Passage | Evidence and limits |
| --- | --- |
| Theorem 1.1 beyond order two | The independent proof for orders three and four and for the threshold in (1.2) is on paper, with two exact calculations in Section 7. Only the non-strict conclusion in all orders also has a separate formal derivation from the earlier theorem. |
| Section 1, (1.3) to (1.5) | The finite coefficient convolution and evaluation are formalized. The graph-cover interpretation, the objective for the Bethe permanent and its variational interpretation are on paper. |
| Lemma 2.1 and (2.1), (2.2) | The sampling identity, the polarization argument on a forest and the capacity of the resulting polynomial are on paper. |
| Lemma 2.2 beyond the scalar implication | Preservation of real stability and the implication from stability to the determinant condition are on paper. The scalar proof allows zero coefficients by perturbation. |
| Lemma 3.1 and Propositions 3.2 and 3.3 | The conditional expectation, rescaling, the two ways of matching positions and the bounds after reserving an edge or row are on paper. |
| Lemma 3.4 | Binet’s formula, the estimate for the interpolated mass and the upper bound on g are used on paper. |
| Lemma 4.1 beyond the scalar estimates | The greedy forest, its prefix ranks and the removal of negative weights are on paper. The Lean summation lemma takes prefix dominance as a hypothesis. |
| Lemma 4.2 and Theorem 1.1(2) | The probability bounds, the two cases according to the largest distance from 0 or 1, the tangent argument for real D and the explicit cutoffs are on paper. |
| Section 5 in order three | The graph choice, the four cases and strictness are on paper. Figure 1 illustrates the graph. The small tests in check_three.py are supplemental. |
| Lemma 6.1 and the reduction in Section 6 | The Poisson and binomial comparison, the derivatives, and the grid and truncation argument are on paper. The audited scalar inequalities are listed separately. |
| Section 7 and Tables 1 and 2 | Two separate Python implementations check the finite bounds and exceptional matrices with exact arithmetic. The decomposition into permutations is proved in Lean. Enumeration and logarithm estimates are outside Lean. |
| Corollary 8.1 beyond order two | The implication from a sharp coefficient statement on the support is formalized. The stated larger ranges for its premise rely on the manuscript. |
| Corollary 1.2 and (8.1) | The abstract convergence arguments are formalized with the inputs in the table. The lower bound via Gurvits, the limsup formula and the identification with the Bethe permanent are on paper. |
| Section 8 on doubling | The grouped-summand counterexample is on paper and checked by check_recursions.py. It leaves open the argument by comparison of full sums. |

The [separate derivation](lean-bridge.md) of the general inequality has a different compiler and an external input. Its two translation files are outside the counts above. See also the [finite calculations](../computations/README.md) and the [attributions](contributions.md).

[Verification record](../verification/README.md) · [Reproduction guide](reproducibility.md)
