# Theorem map

[Paper](https://github.com/yxchen-leo/constant-margin-matrix-inequality/releases/download/v1.3.0/ConstantMarginInequality.pdf) · [Lean project](../lean/README.md) · [Comparison list](../lean/comparator.json) · [Source guide](lean-bridge.md) · [Metadata](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/v1.3.0/formalization.yaml)

## Proof obligations and assumptions

The order $k$ is positive in the original problem. The table $B$ has nonnegative integer entries and both margins $N$. We split at $0<M<N$ and write $m=\min(M,N-M)$. For numerical claims $X$ has nonnegative real entries. A supported permutation uses only nonzero entries. In the statements below, order and margin are independent parameters. The 100 claims are theorem statements, including intermediate implications. Their assumptions vary as shown in the linked Lean types.

| Result | Assumptions | Main dependencies | Obligation | Coverage | Potential pitfall | Check |
| --- | --- | --- | --- | --- | --- | --- |
| (1.1) and (1.4) | All admissible tables | MatrixBridge | Translate a bounded sum to a coefficient ratio | 8–14, 100 | Negative exponent, zero divisors or repeated tables | Signed power, positive denominators and unique encoding |
| Theorem 1.1(2) | $k\ge4$, real $3\le D\le k$ bounds positive row counts, $m\ge\max(3,k/2,T(k,D))$ | Reserve, SelectForest, HighRange | Turn a stable contraction into a strict lower bound | 43–50, 53–60, 69–74 | A row estimate alone does not select a forest | The two cases for the largest fractional deviation are proved on arbitrary inputs |
| Theorem 1.1(1) | $1\le k\le4$, no cutoff on $N$ | SmallOrders, OrderThree, HighRange | Include all smaller and larger split margins | 15–19, 61, 68–71 | Replacing arbitrary margins by a finite search | Reflection, the threshold, the analytic range and the finite range exhaust the domain |
| Tables 1 and 2 | Four entries per row, $1\le m\le11$ | GridPrecision, FiniteWeights, ScoreWitness, TableCounts, OrderFourCases | Establish coverage, sharp rounding, counts and minima | 51–52, 55, 62–67 | Lower witnesses alone need not attain a minimum | Kernel-checked upper witnesses, Hall decomposition, orbit sizes and divisibility |
| Corollary 8.1 | Theorem 1.1 with the support bound on $X$ | Support, Independent, DegreeLifts | Pass to evaluation with equality | 20–27, 72–74, 90 | No perfect matching | Such evaluations vanish, and two supported permutations give strictness |
| Proposition 8.2 and Corollary 1.2 | Any nonnegative $X$, positive degrees and tail index | LiftAverage, BetheMaximum, DegreeLifts | Identify the limit with the ordinary variational value | 80–91 | An eventual comparison yields only a late tail | Two finite bounds and an attained maximum, with zero for an empty feasible set |
| Theorem 9.3 | All but at most one row or column have support size at most two | TiltProduct, TiltOne, TiltTranspose | Prove equality using the labelled layers | 31–36 | A missing bound on the second coordinate of a pair | Lemma 9.1 caps only the first coordinate and fixes both totals |
| Theorem 1.3 | Every admissible table, mixed cell for the loss bound | CrossLoss, CrossDouble, AllMargins, ApplyDouble | Discharge the earlier doubled-order hypothesis | 37–42, 93–100 | Proving only a conditional gap | The general comparison is proved locally before use in twice the order |
| Section 8 on dilation | Fixed order, all positive integral dilations eventually, full-sum step assumed only in item 79 | Dilations, DoubledCycle | Distinguish an implication from a counterexample | 78–79, 92 | Grouped failure could be mistaken for failure of the full sum | The explicit ratio applies to one group. No comparison of full sums under doubling is asserted. |

Appendix A supplies the comparison used in Section 10. The direct arguments for Sections 2–9 do not need it. In the code, $n$ and $m$ generally denote the total and split margins. Some lemmas first choose the smaller margin by assuming $2m\le n$. Item 69 reflects an arbitrary split before applying those lemmas. The unrestricted comparison also works for the empty order under the empty-product conventions. Item 100 keeps the catalogue's positive-order hypothesis.

## Independent statements

Each statement link opens the full Lean type. The order follows the comparison configuration. The first 39 names retain their positions from v1.2.0. Positions 40–42 now give unconditional versions of `Margin.Cross.gap_of_double`, `Margin.Cross.equality_of_double` and `Margin.Cross.evaluation_of_double`, respectively. The three implications remain in the auxiliary audit.

| No. | Statement | Mathematical content | Proof |
| ---: | --- | --- | --- |
| 1 | [`MatchingSlot.contract`](../lean/Challenge.lean#L116-L120) | Lemma 2.2. The capacity estimate from a scalar lower bound and AD ≤ BC, including zeros. | [MatchingSlot](../lean/MatchingSlot.lean#L69) |
| 2 | [`ForestCharge.component`](../lean/Challenge.lean#L127-L130) | Lemma 4.1. Sum of 2x − x² on one component given size and mass bounds. | [ForestCharge](../lean/ForestCharge.lean#L40) |
| 3 | [`ForestCharge.residual`](../lean/Challenge.lean#L132-L136) | Equation (4.1) from the prefix bounds for decreasing weights with nonnegative final value. | [ForestCharge](../lean/ForestCharge.lean#L85) |
| 4 | [`ForestCharge.four_rows`](../lean/Challenge.lean#L138-L140) | Equation (6.1) by summing the four omitted-row bounds. | [ForestCharge](../lean/ForestCharge.lean#L96) |
| 5 | [`ForestCharge.curvature`](../lean/Challenge.lean#L142-L143) | Section 6. Positivity of the final lower bound on the second derivative for r ≤ m, t > 0 and l ≤ 7/10. | [ForestCharge](../lean/ForestCharge.lean#L104) |
| 6 | [`CoverMass.profile`](../lean/Challenge.lean#L151-L156) | Equation (1.4) for one summand on a finite index type under the complementary bounds. | [CoverMass](../lean/CoverMass.lean#L48) |
| 7 | [`TailLimit.log_limit`](../lean/Challenge.lean#L163-L167) | Corollary 1.2. Limit of log P(n) divided by n, given the exponential lower bound and the product comparison on a tail. | [TailLimit](../lean/TailLimit.lean#L70) |
| 8 | [`Margin.positiveDenom`](../lean/Challenge.lean#L178-L180) | Equation (1.1). Every denominator in an admissible summand is positive. | [MatrixBridge](../lean/MatrixBridge.lean#L37) |
| 9 | [`Margin.symmetric`](../lean/Challenge.lean#L182-L183) | Complementation preserves the unnormalized sum in (1.1). | [MatrixBridge](../lean/MatrixBridge.lean#L221) |
| 10 | [`Margin.profileSum`](../lean/Challenge.lean#L185-L187) | Equation (1.4). The normalized rational sum equals convolution divided by the coefficient. | [MatrixBridge](../lean/MatrixBridge.lean#L58) |
| 11 | [`Margin.comparison`](../lean/Challenge.lean#L189-L191) | Equivalence of the unnormalized problem and comparison of the coefficients, using integer exponents. | [MatrixBridge](../lean/MatrixBridge.lean#L65) |
| 12 | [`Margin.unique_matrix`](../lean/Challenge.lean#L193-L194) | Each admissible matrix has exactly one bounded encoding. | [MatrixBridge](../lean/MatrixBridge.lean#L73) |
| 13 | [`Margin.expansion`](../lean/Challenge.lean#L196-L199) | Equation (1.4). Product of the two finite evaluations as a sum with convolution coefficients. | [MatrixBridge](../lean/MatrixBridge.lean#L161) |
| 14 | [`Margin.pointwise`](../lean/Challenge.lean#L201-L204) | Section 8. Product inequality at a nonnegative matrix from the rational bounds on its support. | [MatrixBridge](../lean/MatrixBridge.lean#L184) |
| 15 | [`Margin.perm_equality`](../lean/Challenge.lean#L206-L207) | Theorem 1.1. Equality for every scaled permutation in any order. | [SmallOrders](../lean/SmallOrders.lean#L42) |
| 16 | [`Margin.totalTwo`](../lean/Challenge.lean#L209-L210) | Section 5. Exact order-two sum of one plus the minimum of M, N−M, b and N−b. | [SmallOrders](../lean/SmallOrders.lean#L122) |
| 17 | [`Margin.orderTwo`](../lean/Challenge.lean#L212-L213) | Section 5. Order-two bound with equality exactly at b = 0 or b = N. | [SmallOrders](../lean/SmallOrders.lean#L133) |
| 18 | [`Margin.smallOrders`](../lean/Challenge.lean#L215-L219) | Theorem 1.1(1). Rational catalogue inequality with the additional restriction k ≤ 2. | [SmallOrders](../lean/SmallOrders.lean#L143) |
| 19 | [`Margin.numericalSmall`](../lean/Challenge.lean#L221-L223) | Corollary 8.1. Numerical product inequality in orders one and two. | [SmallOrders](../lean/SmallOrders.lean#L155) |
| 20 | [`Margin.decompose`](../lean/Challenge.lean#L225-L227) | Section 7. Decomposition of an integer matrix of common margin n into n supported permutation matrices. | [Support](../lean/Support.lean#L49) |
| 21 | [`Margin.zero_eval`](../lean/Challenge.lean#L229-L229) | Section 8. All positive degrees vanish in the absence of a supported perfect matching. | [Support](../lean/Support.lean#L88) |
| 22 | [`Margin.evaluated_sharp`](../lean/Challenge.lean#L231-L235) | Corollary 8.1. Product comparison and its equality criterion from the sharp coefficient hypotheses on the support. | [Support](../lean/Support.lean#L132) |
| 23 | [`Margin.sharpSmall`](../lean/Challenge.lean#L237-L238) | Theorem 1.1(1). Sharp coefficient statement on the support for k = 1 or 2. | [Support](../lean/Support.lean#L180) |
| 24 | [`Margin.evaluated_small`](../lean/Challenge.lean#L240-L244) | Corollary 8.1 with the equality criterion unconditionally for k = 1 or 2 and nonnegative matrices. | [Support](../lean/Support.lean#L188) |
| 25 | [`Margin.scaled_coeff`](../lean/Challenge.lean#L246-L246) | Section 8. Every scaled permutation has coefficient one. | [Support](../lean/Support.lean#L204) |
| 26 | [`Margin.matching_bound`](../lean/Challenge.lean#L248-L249) | Section 8. Exponential lower bound from any one permutation in a nonnegative matrix. | [Support](../lean/Support.lean#L215) |
| 27 | [`Margin.positive_iff`](../lean/Challenge.lean#L251-L252) | At any positive margin the evaluation at a nonnegative matrix is positive exactly when there is a supported perfect matching. | [Support](../lean/Support.lean#L224) |
| 28 | [`Margin.from_coefficients`](../lean/Challenge.lean#L256-L259) | Corollary 1.2. Convergence to the infimum from index L given all supported comparisons with both indices at least L. | [CoverLimit](../lean/CoverLimit.lean#L64) |
| 29 | [`Margin.limit_small`](../lean/Challenge.lean#L261-L262) | Corollary 1.2. Convergence to the infimum of any positive tail for nonnegative matrices in orders one and two. | [CoverLimit](../lean/CoverLimit.lean#L75) |
| 30 | [`Margin.from_limsup`](../lean/Challenge.lean#L264-L269) | Corollary 1.2. Convergence and every tail infimum from a global lower bound, eventual upper boundedness and a limsup equal to that lower bound. | [CoverLimit](../lean/CoverLimit.lean#L81) |
| 31 | [`Margin.Tilt.product_ceiling`](../lean/Challenge.lean#L330-L334) | Lemma 9.1. Sharp product bound for unrestricted group counts and a one-sided cap. | [TiltProduct](../lean/TiltProduct.lean#L41) |
| 32 | [`Margin.Tilt.complement_product`](../lean/Challenge.lean#L342-L346) | Proposition 9.2. Sharp row-complement inequality, extending yuka30240, note 2762309. | [TiltComplement](../lean/TiltComplement.lean#L32) |
| 33 | [`Margin.Tilt.one_exception`](../lean/Challenge.lean#L353-L356) | Theorem 9.3. Original rational inequality and equality criterion with one arbitrary row. | [TiltOne](../lean/TiltOne.lean#L67) |
| 34 | [`Margin.Tilt.one_column`](../lean/Challenge.lean#L358-L361) | Theorem 9.3. The independent comparison and equality cases with one unrestricted column. | [TiltTranspose](../lean/TiltTranspose.lean#L43) |
| 35 | [`Margin.Tilt.numerical`](../lean/Challenge.lean#L366-L370) | Section 9. Unconditional evaluation inequality and equality cases for one exceptional row. | [TiltNumerical](../lean/TiltNumerical.lean#L37) |
| 36 | [`Margin.Tilt.limit`](../lean/Challenge.lean#L372-L373) | Section 9 and Corollary 1.2. Convergence of the rooted evaluations to the tail infimum on the same supports. | [TiltNumerical](../lean/TiltNumerical.lean#L45) |
| 37 | [`Margin.Cross.cell_values`](../lean/Challenge.lean#L384-L386) | Lemma 10.1. Exact range of the split at a single prescribed entry. | [CrossRange](../lean/CrossRange.lean#L52) |
| 38 | [`Margin.Cross.loss_exact`](../lean/Challenge.lean#L388-L390) | Equation (10.1). All mass lost by the switch comes from disagreeing pairs. | [CrossLoss](../lean/CrossLoss.lean#L30) |
| 39 | [`Margin.Cross.normalized_gap`](../lean/Challenge.lean#L392-L394) | Equation (10.2). Quantified loss under a switch at any mixed entry. | [CrossDouble](../lean/CrossDouble.lean#L45) |
| 40 | [`Margin.Cross.gap_all_orders`](../lean/Challenge.lean#L396-L399) | Theorem 1.3. Strictness and the explicit squared gap at every nonpermutation table. | [ApplyDouble](../lean/ApplyDouble.lean#L37) |
| 41 | [`Margin.Cross.rational_all_orders`](../lean/Challenge.lean#L401-L403) | Theorem 1.3. All-order rational lower bound and equality exactly at scaled permutations. | [ApplyDouble](../lean/ApplyDouble.lean#L43) |
| 42 | [`Margin.Cross.evaluations_all_orders`](../lean/Challenge.lean#L405-L409) | Section 10 and Corollary 8.1. For nonnegative matrices, equality holds precisely for at most one supported permutation. | [ApplyDouble](../lean/ApplyDouble.lean#L63) |
| 43 | [`MatchingSlot.binary_pair`](../lean/Challenge.lean#L453-L461) | Lemma 2.2. The stable binary contraction preserves stability and a positive lower bound for capacity. | [StableSlots](../lean/StableSlots.lean#L139) |
| 44 | [`ForestSample.capacity`](../lean/Challenge.lean#L474-L477) | Section 2. A probability generating polynomial has capacity one at its vector of means. | [Attachment](../lean/Attachment.lean#L84) |
| 45 | [`LargeMargin.row_charge`](../lean/Challenge.lean#L492-L495) | Section 4. The tangent bound summed over a row with support bounded by a real number D ≥ 2. | [LargeMargin](../lean/LargeMargin.lean#L56) |
| 46 | [`Margin.Rem.R_pos`](../lean/Challenge.lean#L504-L504) | Lemma 3.4. The Stirling remainder is positive on the positive half-line. | [StirlingScale](../lean/StirlingScale.lean#L96) |
| 47 | [`Margin.Rem.R_lt`](../lean/Challenge.lean#L506-L506) | Lemma 3.4. The Stirling remainder decreases strictly. | [StirlingScale](../lean/StirlingScale.lean#L87) |
| 48 | [`Margin.Rem.scale`](../lean/Challenge.lean#L508-L509) | Lemma 3.4. The difference of the remainders at x and cx is nondecreasing for 0 < c ≤ 1. | [StirlingScale](../lean/StirlingScale.lean#L100) |
| 49 | [`Margin.Sparse.choose`](../lean/Challenge.lean#L538-L540) | Lemma 4.1. Select a forest satisfying the residual estimate for arbitrary real weights under the fractional inequalities. | [FractionalForest](../lean/FractionalForest.lean#L89) |
| 50 | [`Margin.Atom.peak`](../lean/Challenge.lean#L547-L548) | Lemma 4.2. At positive counts the hypergeometric mass is at most 25/46 in the stated range. | [AdjacentPeak](../lean/AdjacentPeak.lean#L145) |
| 51 | [`OrderFour.grid`](../lean/Challenge.lean#L560-L562) | Equation (6.3). The strict grid inequality holds for every nonpure ordered row in the small-margin range. | [Grid](../lean/Grid.lean#L143) |
| 52 | [`OrderFour.indivisible`](../lean/Challenge.lean#L568-L571) | Section 7. Given both score bounds, a single indivisible entry forces a negative sum of four scores. | [ExceptionRows](../lean/ExceptionRows.lean#L47) |
| 53 | [`Margin.Board.g_lt`](../lean/Challenge.lean#L601-L602) | Lemma 3.5. The logarithmic upper bound for the binomial mass at the mean. | [ContinuousMass](../lean/ContinuousMass.lean#L54) |
| 54 | [`Margin.Board.cost_lt`](../lean/Challenge.lean#L604-L605) | Lemma 3.5. The strict upper bound on the cost of any proper nonempty group. | [ContinuousMass](../lean/ContinuousMass.lean#L89) |
| 55 | [`Margin.Board.S_large`](../lean/Challenge.lean#L613-L614) | Section 6. Every nonpure row has negative score for 1 ≤ m ≤ 11 and N ≥ 8m. | [RowScore](../lean/RowScore.lean#L32) |
| 56 | [`Margin.Board.estimate`](../lean/Challenge.lean#L623-L625) | Sections 3 and 6. Positivity of Z and the bound on −log Z for any reserved row. | [SelectForest](../lean/SelectForest.lean#L81) |
| 57 | [`Margin.Board.average`](../lean/Challenge.lean#L627-L628) | Equation (6.1). The average over the four choices of reserved row. | [SelectForest](../lean/SelectForest.lean#L101) |
| 58 | [`Margin.Board.strict_S`](../lean/Challenge.lean#L630-L631) | Section 6. Negative total row score gives strict inequality in order four. | [SelectForest](../lean/SelectForest.lean#L113) |
| 59 | [`Margin.Board.large`](../lean/Challenge.lean#L633-L636) | Theorem 1.1(2). Strictness at nonscaled tables above the threshold for the smaller margin. | [HighRange](../lean/HighRange.lean#L19) |
| 60 | [`Margin.Board.threshold_examples`](../lean/Challenge.lean#L638-L644) | Section 1. The six strict lower and upper bounds giving the example cutoffs for orders four to six. | [HighRange](../lean/HighRange.lean#L60) |
| 61 | [`Margin.Board.four`](../lean/Challenge.lean#L646-L647) | Theorem 1.1(1). Order-four strictness after reflection to the smaller margin. | [HighRange](../lean/HighRange.lean#L87) |
| 62 | [`Margin.LogBox.tight_grid`](../lean/Challenge.lean#L675-L678) | Table 1. The count and the exact rounding down of the minimum gap in thousandths at each margin. | [GridPrecision](../lean/GridPrecision.lean#L144) |
| 63 | [`Margin.LogBox.grid_count`](../lean/Challenge.lean#L680-L680) | Table 1. The number of sorted nonpure rows on the ten grids totals 109. | [GridPrecision](../lean/GridPrecision.lean#L176) |
| 64 | [`Margin.LogBox.reduce`](../lean/Challenge.lean#L682-L684) | Section 7. For 1 ≤ m ≤ 11 after reflection, a nonpure row implies negative total score or a fully divisible exception. | [FiniteWeights](../lean/FiniteWeights.lean#L237) |
| 65 | [`Margin.LogBox.rounded_scores`](../lean/Challenge.lean#L686-L692) | Table 2. Both score bounds hold with witnesses to sharp rounding upwards in millionths. | [ScoreWitness](../lean/ScoreWitness.lean#L125) |
| 66 | [`Margin.Orbit.table_counts`](../lean/Challenge.lean#L714-L716) | Table 2. Exact labelled and orbit counts for all six divisible families. | [TableCounts](../lean/TableCounts.lean#L78) |
| 67 | [`Margin.Orbit.strict_minima`](../lean/Challenge.lean#L721-L727) | Table 2. The six strict minima as least elements of the rational value sets. | [OrderFourCases](../lean/OrderFourCases.lean#L58) |
| 68 | [`Margin.Three.three`](../lean/Challenge.lean#L734-L735) | Theorem 1.1(1). Order-three strictness after reflection to the smaller margin. | [OrderThree](../lean/OrderThree.lean#L98) |
| 69 | [`Margin.Independent.normalized`](../lean/Challenge.lean#L751-L753) | Theorem 1.1. The independent bound for Z with equality precisely at scaled permutations in both ranges. | [Independent](../lean/Independent.lean#L49) |
| 70 | [`Margin.Independent.rational`](../lean/Challenge.lean#L755-L758) | Theorem 1.1. Original signed rational lower bound and equality criterion in both ranges. | [Independent](../lean/Independent.lean#L60) |
| 71 | [`Margin.Independent.coefficient`](../lean/Challenge.lean#L760-L763) | Theorem 1.1 and (1.4). Sharp comparison of factorial coefficients in both ranges. | [Independent](../lean/Independent.lean#L69) |
| 72 | [`Margin.Independent.supported`](../lean/Challenge.lean#L765-L766) | Corollary 8.1. The sharp comparison applies on every contributing exponent table. | [Independent](../lean/Independent.lean#L87) |
| 73 | [`Margin.Independent.numerical`](../lean/Challenge.lean#L768-L772) | Corollary 8.1. Numerical product inequality with equality exactly for at most one supported permutation. | [Independent](../lean/Independent.lean#L96) |
| 74 | [`Margin.Independent.degrees`](../lean/Challenge.lean#L774-L778) | Corollary 8.1. The same sharp product inequality for powers of the rooted evaluations. | [Independent](../lean/Independent.lean#L110) |
| 75 | [`Margin.Independent.tail`](../lean/Challenge.lean#L780-L782) | Section 8. Convergence to the infimum of any positive tail starting in the independent range. | [Independent](../lean/Independent.lean#L118) |
| 76 | [`Margin.Independent.onset`](../lean/Challenge.lean#L784-L785) | Section 8. For each order there is an onset valid for every support. | [Independent](../lean/Independent.lean#L126) |
| 77 | [`Margin.Independent.eventually_sharp`](../lean/Challenge.lean#L787-L789) | Section 8. Eventual sharp comparisons and convergence to the infimum of the corresponding tail. | [Independent](../lean/Independent.lean#L135) |
| 78 | [`Margin.Independent.eventual`](../lean/Challenge.lean#L793-L794) | Section 8. The normalized inequality holds under all sufficiently large integral dilations. | [Dilations](../lean/Dilations.lean#L25) |
| 79 | [`Margin.Independent.from_doubling`](../lean/Challenge.lean#L796-L800) | Section 8. Conditional implication from the full-sum doubling comparison at every dyadic step. | [Dilations](../lean/Dilations.lean#L37) |
| 80 | [`Margin.Parts.average`](../lean/Challenge.lean#L818-L818) | Section 8. Exact expectation of the permanent of a uniform permutation lift, including all factorial factors. | [LiftAverage](../lean/LiftAverage.lean#L124) |
| 81 | [`Margin.Bethe.finite_lower`](../lean/Challenge.lean#L837-L838) | Proposition 8.2. The nth power of every feasible Bethe objective bounds the finite evaluation below. | [BetheLower](../lean/BetheLower.lean#L112) |
| 82 | [`Margin.Bethe.finite_upper`](../lean/Challenge.lean#L840-L842) | Proposition 8.2. The polynomial-factor upper bound given a nonnegative upper bound for every feasible objective. | [BinomialCentre](../lean/BinomialCentre.lean#L151) |
| 83 | [`Margin.Bethe.maximizer`](../lean/Challenge.lean#L850-L851) | Equation (1.5). The variational value is attained whenever the feasible set is nonempty. | [BetheMaximum](../lean/BetheMaximum.lean#L88) |
| 84 | [`Margin.Bethe.bounds`](../lean/Challenge.lean#L853-L855) | Proposition 8.2 and (8.1). The two finite-degree bounds hold simultaneously for the ordinary Bethe permanent. | [BetheMaximum](../lean/BetheMaximum.lean#L99) |
| 85 | [`Margin.Bethe.no_matching`](../lean/Challenge.lean#L857-L858) | Section 8. Without a supported matching the feasible set is empty and the variational value is zero. | [BetheMaximum](../lean/BetheMaximum.lean#L115) |
| 86 | [`Margin.Bethe.variational_limit`](../lean/Challenge.lean#L860-L862) | Corollary 1.2. The rooted evaluations converge to the ordinary Bethe permanent and every positive tail has this infimum. | [BetheMaximum](../lean/BetheMaximum.lean#L152) |
| 87 | [`Margin.Bethe.limsup_eq`](../lean/Challenge.lean#L864-L865) | Equation (8.2). The limsup of the rooted evaluations is the ordinary Bethe permanent. | [BetheMaximum](../lean/BetheMaximum.lean#L163) |
| 88 | [`Margin.Bethe.gurvits`](../lean/Challenge.lean#L869-L870) | Section 8. The permanent dominates each feasible Bethe value in degree one. | [DegreeLifts](../lean/DegreeLifts.lean#L56) |
| 89 | [`Margin.Bethe.every_lift`](../lean/Challenge.lean#L872-L873) | Section 8. Every individual permutation lift satisfies the lower bound by the corresponding power of the Bethe permanent. | [DegreeLifts](../lean/DegreeLifts.lean#L108) |
| 90 | [`Margin.Bethe.product`](../lean/Challenge.lean#L875-L879) | Corollary 8.1. The actual finite-cover degrees satisfy the product comparison and equality criterion in the independent range. | [DegreeLifts](../lean/DegreeLifts.lean#L25) |
| 91 | [`Margin.Bethe.lift_limit`](../lean/Challenge.lean#L881-L883) | Corollary 1.2. Exact variational limit and every positive-tail infimum for the roots of the expected permanents. | [DegreeLifts](../lean/DegreeLifts.lean#L33) |
| 92 | [`Margin.Cycle.obstruction`](../lean/Challenge.lean#L912-L915) | Section 8. The cyclic example of order twelve has two ordered decompositions and grouped ratio 2(49/52)¹² below one. | [DoubledCycle](../lean/DoubledCycle.lean#L154) |
| 93 | [`Margin.Cross.weak_all_orders`](../lean/Challenge.lean#L921-L922) | Appendix A. The weak rational inequality in every order, following the earlier argument of yukiiqwq245. | [ApplyDouble](../lean/ApplyDouble.lean#L22) |
| 94 | [`Margin.Cross.quantitative_all_orders`](../lean/Challenge.lean#L924-L927) | Theorem 1.3. Explicit squared gap in the original rational quantities at every nonscaled table. | [ApplyDouble](../lean/ApplyDouble.lean#L49) |
| 95 | [`Margin.Cross.coefficients_all_orders`](../lean/Challenge.lean#L929-L932) | Theorem 1.3 and (1.4). Unrestricted coefficient comparison and exact equality criterion. | [ApplyDouble](../lean/ApplyDouble.lean#L57) |
| 96 | [`Margin.Cross.root_limit_all_orders`](../lean/Challenge.lean#L934-L936) | Section 10. The all-order comparison also gives convergence to the infimum of each positive tail. | [ApplyDouble](../lean/ApplyDouble.lean#L73) |
| 97 | [`Margin.Cross.expectation_equality`](../lean/Challenge.lean#L938-L942) | Section 10. Unrestricted product and equality for actual expected permanents. | [ExpectedLift](../lean/ExpectedLift.lean#L20) |
| 98 | [`Margin.Cross.degree_product`](../lean/Challenge.lean#L944-L948) | Section 10. Unrestricted product and equality for powers of the finite-cover Bethe permanents. | [ExpectedLift](../lean/ExpectedLift.lean#L28) |
| 99 | [`Margin.Cross.permutation_lift_limit`](../lean/Challenge.lean#L950-L953) | Section 10. The roots of the expected permanents converge to each positive-tail infimum via the all-order comparison. | [ExpectedLift](../lean/ExpectedLift.lean#L37) |
| 100 | [`verified_MO198423`](../lean/Challenge.lean#L979-L979) | MathOverflow 198423. Original rational target as formalized by @caprest, for every positive order and all interior margins. | [ApplyDouble](../lean/ApplyDouble.lean#L82) |

## Additional public theorems

The 1,062 statements below have proofs and individual axiom reports. They are included in the kernel replay. Only the 100 above have a second, separately compiled statement in Challenge. This index groups the rest by file in import order. The names in [audit.json](../lean/audit.json) are fully qualified.

### [MatchingSlot](../lean/MatchingSlot.lean)

Section 2. Polarization, limit closure, binary contraction and capacity.

[`MatchingSlot.slotRayleigh`](../lean/MatchingSlot.lean#L24) · [`MatchingSlot.slotYoung`](../lean/MatchingSlot.lean#L28) · [`MatchingSlot.witness`](../lean/MatchingSlot.lean#L36)

### [SlotPolar](../lean/SlotPolar.lean)

Section 2. Polarization, limit closure, binary contraction and capacity.

[`Margin.Polar.up_ne`](../lean/SlotPolar.lean#L19) · [`Margin.Polar.disk`](../lean/SlotPolar.lean#L24) · [`Margin.Polar.aggregate`](../lean/SlotPolar.lean#L41) · [`Margin.Polar.open_one`](../lean/SlotPolar.lean#L56) · [`Margin.Polar.release_mul`](../lean/SlotPolar.lean#L86) · [`Margin.Polar.single`](../lean/SlotPolar.lean#L101) · [`Margin.Polar.quadratic`](../lean/SlotPolar.lean#L122)

### [GroupChoose](../lean/GroupChoose.lean)

Section 2. Polarization, limit closure, binary contraction and capacity.

[`Margin.Sample.series`](../lean/GroupChoose.lean#L29) · [`Margin.Sample.edge_gen`](../lean/GroupChoose.lean#L47) · [`Margin.Sample.expansion`](../lean/GroupChoose.lean#L55) · [`Margin.Sample.diag_E`](../lean/GroupChoose.lean#L59) · [`Margin.Sample.diag`](../lean/GroupChoose.lean#L70) · [`Margin.Sample.ways_total`](../lean/GroupChoose.lean#L74) · [`Margin.Sample.law_total`](../lean/GroupChoose.lean#L81) · [`Margin.Sample.law_nonneg`](../lean/GroupChoose.lean#L88) · [`Margin.Sample.law_spec`](../lean/GroupChoose.lean#L91) · [`Margin.Sample.law_bound`](../lean/GroupChoose.lean#L99) · [`Margin.Sample.hyper_pos`](../lean/GroupChoose.lean#L116) · [`Margin.Sample.hyper_symm`](../lean/GroupChoose.lean#L121) · [`Margin.Sample.law_series`](../lean/GroupChoose.lean#L133) · [`Margin.Sample.joined`](../lean/GroupChoose.lean#L141) · [`Margin.Sample.split_row`](../lean/GroupChoose.lean#L147) · [`Margin.Sample.outside_total`](../lean/GroupChoose.lean#L156) · [`Margin.Sample.restricted`](../lean/GroupChoose.lean#L161) · [`Margin.Sample.marginal`](../lean/GroupChoose.lean#L185) · [`Margin.Sample.choose_moment`](../lean/GroupChoose.lean#L203) · [`Margin.Sample.hyper_moment`](../lean/GroupChoose.lean#L220) · [`Margin.Sample.law_mean`](../lean/GroupChoose.lean#L237)

### [GroupPolar](../lean/GroupPolar.lean)

Section 2. Polarization, limit closure, binary contraction and capacity.

[`Margin.Sample.sum_addOne`](../lean/GroupPolar.lean#L19) · [`Margin.Sample.prod_addOne`](../lean/GroupPolar.lean#L22) · [`Margin.Sample.E_addOne`](../lean/GroupPolar.lean#L28) · [`Margin.Sample.E_zero`](../lean/GroupPolar.lean#L34) · [`Margin.Sample.E_excess`](../lean/GroupPolar.lean#L39) · [`Margin.Sample.down`](../lean/GroupPolar.lean#L47) · [`Margin.Sample.up`](../lean/GroupPolar.lean#L64) · [`Margin.Sample.step`](../lean/GroupPolar.lean#L77) · [`Margin.Sample.chance_support`](../lean/GroupPolar.lean#L89) · [`Margin.Sample.extract`](../lean/GroupPolar.lean#L95) · [`Margin.Sample.polarize`](../lean/GroupPolar.lean#L106) · [`Margin.Sample.average_ne`](../lean/GroupPolar.lean#L136) · [`Margin.Sample.transfer`](../lean/GroupPolar.lean#L143)

### [Attachment](../lean/Attachment.lean)

Section 2. Polarization, limit closure, binary contraction and capacity.

[`ForestSample.fibre_pos`](../lean/Attachment.lean#L22) · [`ForestSample.left`](../lean/Attachment.lean#L27) · [`ForestSample.right`](../lean/Attachment.lean#L35) · [`ForestSample.normalized`](../lean/Attachment.lean#L44) · [`ForestSample.shift_polar`](../lean/Attachment.lean#L51) · [`ForestSample.lower`](../lean/Attachment.lean#L68)

### [SlotLimits](../lean/SlotLimits.lean)

Section 2. Polarization, limit closure, binary contraction and capacity.

[`Margin.Polar.product_estimate`](../lean/SlotLimits.lean#L17) · [`Margin.Polar.growth`](../lean/SlotLimits.lean#L29) · [`Margin.Polar.degree_bound`](../lean/SlotLimits.lean#L57) · [`Margin.Polar.eval_along`](../lean/SlotLimits.lean#L66) · [`Margin.Polar.radius`](../lean/SlotLimits.lean#L70) · [`Margin.Polar.limit`](../lean/SlotLimits.lean#L79) · [`Margin.Polar.real_mul_up`](../lean/SlotLimits.lean#L98) · [`Margin.Polar.bi_lim`](../lean/SlotLimits.lean#L104) · [`Margin.Polar.minor`](../lean/SlotLimits.lean#L118) · [`Margin.Polar.negative_cross`](../lean/SlotLimits.lean#L132)

### [StableSlots](../lean/StableSlots.lean)

Section 2. Polarization, limit closure, binary contraction and capacity.

[`MatchingSlot.quadratic_mix`](../lean/StableSlots.lean#L18) · [`MatchingSlot.approx_ne`](../lean/StableSlots.lean#L26) · [`MatchingSlot.stable_linear`](../lean/StableSlots.lean#L41) · [`MatchingSlot.val_cast`](../lean/StableSlots.lean#L70) · [`MatchingSlot.specialize`](../lean/StableSlots.lean#L74) · [`MatchingSlot.determinant`](../lean/StableSlots.lean#L90) · [`MatchingSlot.val_contract`](../lean/StableSlots.lean#L104) · [`MatchingSlot.val_contract_C`](../lean/StableSlots.lean#L109) · [`MatchingSlot.contracted_stable`](../lean/StableSlots.lean#L116)

### [GroupBounds](../lean/GroupBounds.lean)

Section 2. Polarization, limit closure, binary contraction and capacity.

[`Margin.Binary.mean_pos`](../lean/GroupBounds.lean#L23) · [`Margin.Binary.mean_eq`](../lean/GroupBounds.lean#L26) · [`Margin.Binary.mean_bound`](../lean/GroupBounds.lean#L36) · [`Margin.Binary.polar_two`](../lean/GroupBounds.lean#L78) · [`Margin.Binary.chance_nonneg`](../lean/GroupBounds.lean#L90) · [`Margin.Binary.tail_le`](../lean/GroupBounds.lean#L93) · [`Margin.Binary.fee_nonneg`](../lean/GroupBounds.lean#L102) · [`Margin.Binary.fee_symm`](../lean/GroupBounds.lean#L105) · [`Margin.Binary.fee_step`](../lean/GroupBounds.lean#L112) · [`Margin.Binary.fee_rec`](../lean/GroupBounds.lean#L137) · [`Margin.Binary.paid_eq`](../lean/GroupBounds.lean#L169) · [`Margin.Binary.beta_split`](../lean/GroupBounds.lean#L174) · [`Margin.Binary.next_prod`](../lean/GroupBounds.lean#L180) · [`Margin.Binary.lift_R`](../lean/GroupBounds.lean#L186) · [`Margin.Binary.lift_C`](../lean/GroupBounds.lean#L196) · [`Margin.Binary.Duo.split_stable`](../lean/GroupBounds.lean#L208) · [`Margin.Binary.Duo.split_bound`](../lean/GroupBounds.lean#L219) · [`Margin.Binary.two_expand`](../lean/GroupBounds.lean#L249) · [`Margin.Binary.Duo.next`](../lean/GroupBounds.lean#L254) · [`Margin.Binary.Duo.after`](../lean/GroupBounds.lean#L271) · [`Margin.Binary.Duo.vacant`](../lean/GroupBounds.lean#L297) · [`Margin.Binary.collapse`](../lean/GroupBounds.lean#L307) · [`Margin.Binary.Duo.close`](../lean/GroupBounds.lean#L319)

### [VertexLaw](../lean/VertexLaw.lean)

Lemma 2.1. Vertex distributions and stability of attachment on forests.

[`Margin.Sample.Setup.width_le`](../lean/VertexLaw.lean#L49) · [`Margin.Sample.Setup.dist_total`](../lean/VertexLaw.lean#L53) · [`Margin.Sample.Setup.dist_nonneg`](../lean/VertexLaw.lean#L57) · [`Margin.Sample.Setup.base_total`](../lean/VertexLaw.lean#L59) · [`Margin.Sample.Setup.base_nonneg`](../lean/VertexLaw.lean#L63) · [`Margin.Sample.Setup.base_free`](../lean/VertexLaw.lean#L67) · [`Margin.Sample.Setup.Free.integrate`](../lean/VertexLaw.lean#L82) · [`Margin.Sample.Setup.base_marginal`](../lean/VertexLaw.lean#L99) · [`Margin.Sample.Setup.raw_spec`](../lean/VertexLaw.lean#L105) · [`Margin.Sample.Setup.bounds`](../lean/VertexLaw.lean#L110) · [`Margin.Sample.Setup.initial`](../lean/VertexLaw.lean#L124) · [`Margin.Sample.Setup.qualified`](../lean/VertexLaw.lean#L133)

### [LeafStep](../lean/LeafStep.lean)

Lemma 2.1. Vertex distributions and stability of attachment on forests.

[`Margin.Sample.Setup.Adj.symm`](../lean/LeafStep.lean#L31) · [`Margin.Sample.Setup.K_nonneg`](../lean/LeafStep.lean#L35) · [`Margin.Sample.Setup.Adj.feasible`](../lean/LeafStep.lean#L39) · [`Margin.Sample.Setup.mass_pos`](../lean/LeafStep.lean#L49) · [`Margin.Sample.Setup.Adj.mass_eq`](../lean/LeafStep.lean#L55) · [`Margin.Sample.Setup.Adj.flip`](../lean/LeafStep.lean#L63) · [`Margin.Sample.Setup.Adj.refresh`](../lean/LeafStep.lean#L71) · [`Margin.Sample.Setup.Adj.edge_sum`](../lean/LeafStep.lean#L78) · [`Margin.Sample.Setup.Adj.row_sum`](../lean/LeafStep.lean#L88) · [`Margin.Sample.Setup.Adj.condition`](../lean/LeafStep.lean#L114) · [`Margin.Sample.Setup.Adj.integral`](../lean/LeafStep.lean#L134) · [`Margin.Sample.Setup.Adj.inherit`](../lean/LeafStep.lean#L153) · [`Margin.Sample.Setup.Adj.marginal`](../lean/LeafStep.lean#L171) · [`Margin.Sample.Setup.separate`](../lean/LeafStep.lean#L179) · [`Margin.Sample.Setup.old_factor`](../lean/LeafStep.lean#L195) · [`Margin.Sample.Setup.new_factor`](../lean/LeafStep.lean#L212) · [`Margin.Sample.Setup.Adj.old_poly`](../lean/LeafStep.lean#L232) · [`Margin.Sample.Setup.Adj.new_poly`](../lean/LeafStep.lean#L248) · [`Margin.Sample.Setup.Adj.stable`](../lean/LeafStep.lean#L265)

### [ForestLaw](../lean/ForestLaw.lean)

Lemma 2.1. Vertex distributions and stability of attachment on forests.

[`Margin.Sample.Links.mem_ports`](../lean/ForestLaw.lean#L45) · [`Margin.Sample.Links.free_port`](../lean/ForestLaw.lean#L50) · [`Margin.Sample.Links.isolated_freeAt`](../lean/ForestLaw.lean#L55) · [`Margin.Sample.Links.ports_insert`](../lean/ForestLaw.lean#L60) · [`Margin.Sample.Links.swap`](../lean/ForestLaw.lean#L65) · [`Margin.Sample.Links.weight_valid`](../lean/ForestLaw.lean#L71) · [`Margin.Sample.Links.weight_nonneg`](../lean/ForestLaw.lean#L75) · [`Margin.Sample.Links.kernel_update`](../lean/ForestLaw.lean#L79) · [`Margin.Sample.Links.independent`](../lean/ForestLaw.lean#L86) · [`Margin.Sample.Links.weight_insert`](../lean/ForestLaw.lean#L94) · [`Margin.Sample.Links.forest`](../lean/ForestLaw.lean#L106) · [`Margin.Sample.Links.forest_good`](../lean/ForestLaw.lean#L123)

### [SplitGroups](../lean/SplitGroups.lean)

Sections 2–3. Matched groups, the table sum, tilts and a reserved edge or row.

[`Margin.Binary.tilt_prod`](../lean/SplitGroups.lean#L24) · [`Margin.Binary.Good.scale`](../lean/SplitGroups.lean#L28) · [`Margin.Binary.Good.total`](../lean/SplitGroups.lean#L46) · [`Margin.Sample.Setup.prob_pos`](../lean/SplitGroups.lean#L58) · [`Margin.Sample.Setup.Adj.probs`](../lean/SplitGroups.lean#L62) · [`Margin.Sample.Setup.patch_all`](../lean/SplitGroups.lean#L70) · [`Margin.Sample.Setup.factors`](../lean/SplitGroups.lean#L74) · [`Margin.Sample.Setup.Adj.two`](../lean/SplitGroups.lean#L87) · [`Margin.Sample.Links.fee_nn`](../lean/SplitGroups.lean#L118) · [`Margin.Sample.Links.close`](../lean/SplitGroups.lean#L121) · [`Margin.Sample.Links.contract`](../lean/SplitGroups.lean#L137)

### [TiltKernel](../lean/TiltKernel.lean)

Lemma 9.1. Clipped increments and strict comparison of grids.

[`Margin.Tilt.gradient`](../lean/TiltKernel.lean#L31) · [`Margin.Tilt.convex`](../lean/TiltKernel.lean#L38) · [`Margin.Tilt.strict_kernel`](../lean/TiltKernel.lean#L54) · [`Margin.Tilt.decreasing`](../lean/TiltKernel.lean#L66) · [`Margin.Tilt.strict_clip`](../lean/TiltKernel.lean#L70) · [`Margin.Tilt.kernel_at`](../lean/TiltKernel.lean#L75)

### [TiltBlock](../lean/TiltBlock.lean)

Lemma 9.1. Clipped increments and strict comparison of grids.

[`Margin.Tilt.node_pos`](../lean/TiltBlock.lean#L26) · [`Margin.Tilt.interlace`](../lean/TiltBlock.lean#L30) · [`Margin.Tilt.block_estimate`](../lean/TiltBlock.lean#L54) · [`Margin.Tilt.block_tail`](../lean/TiltBlock.lean#L68) · [`Margin.Tilt.improve`](../lean/TiltBlock.lean#L84) · [`Margin.Tilt.block_order`](../lean/TiltBlock.lean#L93) · [`Margin.Tilt.first_strict`](../lean/TiltBlock.lean#L102)

### [TiltWindow](../lean/TiltWindow.lean)

Lemma 9.1. Clipped increments and strict comparison of grids.

[`Margin.Tilt.choose_ratio`](../lean/TiltWindow.lean#L28) · [`Margin.Tilt.step`](../lean/TiltWindow.lean#L36) · [`Margin.Tilt.value_eq`](../lean/TiltWindow.lean#L46) · [`Margin.Tilt.window_mono`](../lean/TiltWindow.lean#L52) · [`Margin.Tilt.value_le`](../lean/TiltWindow.lean#L56) · [`Margin.Tilt.window_blocks`](../lean/TiltWindow.lean#L61) · [`Margin.Tilt.average_order`](../lean/TiltWindow.lean#L77) · [`Margin.Tilt.average_strict`](../lean/TiltWindow.lean#L84) · [`Margin.Tilt.average_mono`](../lean/TiltWindow.lean#L92)

### [TiltPeak](../lean/TiltPeak.lean)

Lemma 9.1. Clipped increments and strict comparison of grids.

[`Margin.Tilt.tilt_pos`](../lean/TiltPeak.lean#L24) · [`Margin.Tilt.tilt_lt`](../lean/TiltPeak.lean#L26) · [`Margin.Tilt.before`](../lean/TiltPeak.lean#L31) · [`Margin.Tilt.after`](../lean/TiltPeak.lean#L41) · [`Margin.Tilt.at_mode`](../lean/TiltPeak.lean#L52) · [`Margin.Tilt.saturate`](../lean/TiltPeak.lean#L61) · [`Margin.Tilt.unique_mode`](../lean/TiltPeak.lean#L72) · [`Margin.Tilt.strong_average`](../lean/TiltPeak.lean#L97)

### [TiltPlane](../lean/TiltPlane.lean)

Lemma 9.1. Clipped increments and strict comparison of grids.

[`Margin.Tilt.strict_middle`](../lean/TiltPlane.lean#L25) · [`Margin.Tilt.strict_boundary`](../lean/TiltPlane.lean#L37) · [`Margin.Tilt.strict_zero`](../lean/TiltPlane.lean#L41) · [`Margin.Tilt.slack_strict`](../lean/TiltPlane.lean#L47) · [`Margin.Tilt.slack_plane`](../lean/TiltPlane.lean#L57)

### [TiltProduct](../lean/TiltProduct.lean)

Lemma 9.1. Clipped increments and strict comparison of grids.

[`Margin.Tilt.log_difference`](../lean/TiltProduct.lean#L25)

### [CoverMass](../lean/CoverMass.lean)

Section 1. Rational coefficients, normalization and evaluation.

[`CoverMass.choose_value`](../lean/CoverMass.lean#L21) · [`CoverMass.edge`](../lean/CoverMass.lean#L30)

### [MatrixBridge](../lean/MatrixBridge.lean)

Section 1. Rational coefficients, normalization and evaluation.

[`Margin.legal_iff`](../lean/MatrixBridge.lean#L14) · [`Margin.bound`](../lean/MatrixBridge.lean#L19) · [`Margin.complement`](../lean/MatrixBridge.lean#L22) · [`Margin.room`](../lean/MatrixBridge.lean#L31) · [`Margin.coeff_pos`](../lean/MatrixBridge.lean#L42) · [`Margin.ratio`](../lean/MatrixBridge.lean#L47) · [`Margin.mem_matrices`](../lean/MatrixBridge.lean#L81) · [`Margin.combine_mem`](../lean/MatrixBridge.lean#L91) · [`Margin.regroup`](../lean/MatrixBridge.lean#L142)

### [SmallOrders](../lean/SmallOrders.lean)

Section 5. Orders one and two.

[`Margin.scaled_mem`](../lean/SmallOrders.lean#L12) · [`Margin.scaled_only`](../lean/SmallOrders.lean#L15) · [`Margin.one_scaled`](../lean/SmallOrders.lean#L53) · [`Margin.one_eq`](../lean/SmallOrders.lean#L61) · [`Margin.entries_two`](../lean/SmallOrders.lean#L65) · [`Margin.weightTwo`](../lean/SmallOrders.lean#L72) · [`Margin.twoCount`](../lean/SmallOrders.lean#L107)

### [Support](../lean/Support.lean)

Sections 7–8. Permutation decomposition and equality on the support.

[`Margin.hall`](../lean/Support.lean#L15) · [`Margin.has_match`](../lean/Support.lean#L32) · [`Margin.mono_ne`](../lean/Support.lean#L65) · [`Margin.mono_scaled`](../lean/Support.lean#L73) · [`Margin.scaled_of_unique`](../lean/Support.lean#L77) · [`Margin.coef_equal`](../lean/Support.lean#L155)

### [CrossSheets](../lean/CrossSheets.lean)

Section 10. Switching, attainable counts and the exact loss.

[`Margin.Cross.wire_twice`](../lean/CrossSheets.lean#L37) · [`Margin.Cross.wire_eq`](../lean/CrossSheets.lean#L42) · [`Margin.Cross.stitch_at`](../lean/CrossSheets.lean#L58) · [`Margin.Cross.sum_labels`](../lean/CrossSheets.lean#L64) · [`Margin.Cross.prod_labels`](../lean/CrossSheets.lean#L68) · [`Margin.Cross.lift_margins`](../lean/CrossSheets.lean#L72)

### [CrossBoundary](../lean/CrossBoundary.lean)

Section 10. Switching, attainable counts and the exact loss.

[`Margin.Cross.proj_stitch`](../lean/CrossBoundary.lean#L29) · [`Margin.Cross.stitch_proj`](../lean/CrossBoundary.lean#L34) · [`Margin.Cross.stitch_rows`](../lean/CrossBoundary.lean#L50) · [`Margin.Cross.stitch_cols`](../lean/CrossBoundary.lean#L55) · [`Margin.Cross.restore_column`](../lean/CrossBoundary.lean#L62) · [`Margin.Cross.conserve`](../lean/CrossBoundary.lean#L75)

### [CrossPairs](../lean/CrossPairs.lean)

Section 10. Switching, attainable counts and the exact loss.

[`Margin.Cross.domains`](../lean/CrossPairs.lean#L24) · [`Margin.Cross.paired`](../lean/CrossPairs.lean#L66) · [`Margin.Cross.stitch_inj`](../lean/CrossPairs.lean#L70) · [`Margin.Cross.stitch_onto`](../lean/CrossPairs.lean#L78)

### [CrossMass](../lean/CrossMass.lean)

Section 10. Switching, attainable counts and the exact loss.

[`Margin.Cross.blank`](../lean/CrossMass.lean#L34) · [`Margin.Cross.mass_eq`](../lean/CrossMass.lean#L38) · [`Margin.Cross.W_eq`](../lean/CrossMass.lean#L43) · [`Margin.Cross.mass_pos`](../lean/CrossMass.lean#L47) · [`Margin.Cross.W_nonneg`](../lean/CrossMass.lean#L55) · [`Margin.Cross.single_column`](../lean/CrossMass.lean#L58) · [`Margin.Cross.mass_join`](../lean/CrossMass.lean#L69) · [`Margin.Cross.crossed_sum`](../lean/CrossMass.lean#L84) · [`Margin.Cross.W_square`](../lean/CrossMass.lean#L93)

### [TiltComplement](../lean/TiltComplement.lean)

Section 9. Row estimates, labelled layers, transposition and numerical forms.

[`Margin.Tilt.remainder_sum`](../lean/TiltComplement.lean#L25)

### [TiltLayers](../lean/TiltLayers.lean)

Section 9. Row estimates, labelled layers, transposition and numerical forms.

[`Margin.Tilt.piece_size`](../lean/TiltLayers.lean#L30) · [`Margin.Tilt.layers`](../lean/TiltLayers.lean#L37) · [`Margin.Tilt.pick_val`](../lean/TiltLayers.lean#L44) · [`Margin.Tilt.pick_margins`](../lean/TiltLayers.lean#L49) · [`Margin.Tilt.piece_le`](../lean/TiltLayers.lean#L61) · [`Margin.Tilt.pick_legal`](../lean/TiltLayers.lean#L65) · [`Margin.Tilt.recover`](../lean/TiltLayers.lean#L71)

### [TiltCount](../lean/TiltCount.lean)

Section 9. Row estimates, labelled layers, transposition and numerical forms.

[`Margin.Tilt.draws_card`](../lean/TiltCount.lean#L30) · [`Margin.Tilt.draw_size`](../lean/TiltCount.lean#L33) · [`Margin.Tilt.legal_nonempty`](../lean/TiltCount.lean#L36) · [`Margin.Tilt.multiplicity`](../lean/TiltCount.lean#L43) · [`Margin.Tilt.total_choices`](../lean/TiltCount.lean#L56)

### [CrossRange](../lean/CrossRange.lean)

Section 10. Switching, attainable counts and the exact loss.

[`Margin.Cross.sample`](../lean/CrossRange.lean#L24) · [`Margin.Cross.prescribed`](../lean/CrossRange.lean#L39) · [`Margin.Cross.two_values`](../lean/CrossRange.lean#L64)

### [TiltRow](../lean/TiltRow.lean)

Section 9. Row estimates, labelled layers, transposition and numerical forms.

[`Margin.Tilt.row_pos`](../lean/TiltRow.lean#L32) · [`Margin.Tilt.cancel_row`](../lean/TiltRow.lean#L38) · [`Margin.Tilt.row_comparison`](../lean/TiltRow.lean#L52)

### [TiltSparse](../lean/TiltSparse.lean)

Section 9. Row estimates, labelled layers, transposition and numerical forms.

[`Margin.Tilt.off_zero`](../lean/TiltSparse.lean#L26) · [`Margin.Tilt.active_margin`](../lean/TiltSparse.lean#L29) · [`Margin.Tilt.active_split`](../lean/TiltSparse.lean#L33) · [`Margin.Tilt.active_row`](../lean/TiltSparse.lean#L39) · [`Margin.Tilt.reciprocal`](../lean/TiltSparse.lean#L48) · [`Margin.Tilt.sparse_row`](../lean/TiltSparse.lean#L56)

### [TiltPure](../lean/TiltPure.lean)

Section 9. Row estimates, labelled layers, transposition and numerical forms.

[`Margin.Tilt.pure_unique`](../lean/TiltPure.lean#L23) · [`Margin.Tilt.pure_scaled`](../lean/TiltPure.lean#L32) · [`Margin.Tilt.pure_support`](../lean/TiltPure.lean#L44) · [`Margin.Tilt.mass_one_row`](../lean/TiltPure.lean#L55) · [`Margin.Tilt.ref_value`](../lean/TiltPure.lean#L66) · [`Margin.Tilt.W_perm`](../lean/TiltPure.lean#L75)

### [TiltOne](../lean/TiltOne.lean)

Section 9. Row estimates, labelled layers, transposition and numerical forms.

[`Margin.Tilt.impure_strict`](../lean/TiltOne.lean#L26) · [`Margin.Tilt.W_strict`](../lean/TiltOne.lean#L52) · [`Margin.Tilt.one_coefficient`](../lean/TiltOne.lean#L80)

### [CrossLoss](../lean/CrossLoss.lean)

Section 10. Switching, attainable counts and the exact loss.

[`Margin.Cross.mass_floor`](../lean/CrossLoss.lean#L35) · [`Margin.Cross.two_terms`](../lean/CrossLoss.lean#L49) · [`Margin.Cross.switch_gap`](../lean/CrossLoss.lean#L70)

### [CrossDouble](../lean/CrossDouble.lean)

Section 10. Switching, attainable counts and the exact loss.

[`Margin.Cross.ref_pos`](../lean/CrossDouble.lean#L29) · [`Margin.Cross.ref_double`](../lean/CrossDouble.lean#L32) · [`Margin.Cross.ratio_total`](../lean/CrossDouble.lean#L37) · [`Margin.Cross.Z_perm`](../lean/CrossDouble.lean#L42) · [`Margin.Cross.strict_at_cell`](../lean/CrossDouble.lean#L56)

### [SquareLaw](../lean/SquareLaw.lean)

Sections 2–3. Matched groups, the table sum, tilts and a reserved edge or row.

[`Margin.Board.base_sum`](../lean/SquareLaw.lean#L56) · [`Margin.Board.base_bounds`](../lean/SquareLaw.lean#L60) · [`Margin.Board.base_bounds'`](../lean/SquareLaw.lean#L64) · [`Margin.Board.injective`](../lean/SquareLaw.lean#L76) · [`Margin.Board.matched`](../lean/SquareLaw.lean#L80) · [`Margin.Board.covers`](../lean/SquareLaw.lean#L84) · [`Margin.Board.left_dist`](../lean/SquareLaw.lean#L102) · [`Margin.Board.right_dist`](../lean/SquareLaw.lean#L107) · [`Margin.Board.base_formula`](../lean/SquareLaw.lean#L116) · [`Margin.Board.cancel`](../lean/SquareLaw.lean#L124) · [`Margin.Board.contribution`](../lean/SquareLaw.lean#L139) · [`Margin.Board.full`](../lean/SquareLaw.lean#L147) · [`Margin.Board.need_col`](../lean/SquareLaw.lean#L159) · [`Margin.Board.reserve_row`](../lean/SquareLaw.lean#L166) · [`Margin.Board.reserve_edge`](../lean/SquareLaw.lean#L178) · [`Margin.Board.agree_iff`](../lean/SquareLaw.lean#L192)

### [TiltLaw](../lean/TiltLaw.lean)

Sections 2–3. Matched groups, the table sum, tilts and a reserved edge or row.

[`Margin.Board.p_pos`](../lean/TiltLaw.lean#L34) · [`Margin.Board.q_pos`](../lean/TiltLaw.lean#L37) · [`Margin.Board.pq`](../lean/TiltLaw.lean#L40) · [`Margin.Board.g_pos`](../lean/TiltLaw.lean#L44) · [`Margin.Board.correction_pos`](../lean/TiltLaw.lean#L48) · [`Margin.Board.change_pos`](../lean/TiltLaw.lean#L53) · [`Margin.Board.single_edge`](../lean/TiltLaw.lean#L56) · [`Margin.Board.exact_cell`](../lean/TiltLaw.lean#L69) · [`Margin.Board.stretch_pos`](../lean/TiltLaw.lean#L80) · [`Margin.Board.stretch_left`](../lean/TiltLaw.lean#L92) · [`Margin.Board.stretch_right`](../lean/TiltLaw.lean#L105) · [`Margin.Board.stretch_all`](../lean/TiltLaw.lean#L119) · [`Margin.Board.product_bound`](../lean/TiltLaw.lean#L138) · [`Margin.Board.gain_pos`](../lean/TiltLaw.lean#L154) · [`Margin.Board.rowChange_pos`](../lean/TiltLaw.lean#L157) · [`Margin.Board.split_point`](../lean/TiltLaw.lean#L160) · [`Margin.Board.split_test`](../lean/TiltLaw.lean#L178) · [`Margin.Board.split`](../lean/TiltLaw.lean#L190)

### [Reserve](../lean/Reserve.lean)

Sections 2–3. Matched groups, the table sum, tilts and a reserved edge or row.

[`Margin.Board.partial_match`](../lean/Reserve.lean#L19) · [`Margin.Board.edge_product`](../lean/Reserve.lean#L24) · [`Margin.Board.edge_strict`](../lean/Reserve.lean#L51) · [`Margin.Board.mem_away`](../lean/Reserve.lean#L65) · [`Margin.Board.free_away`](../lean/Reserve.lean#L67) · [`Margin.Board.all_away`](../lean/Reserve.lean#L73) · [`Margin.Board.remaining`](../lean/Reserve.lean#L82) · [`Margin.Board.fill_legal`](../lean/Reserve.lean#L87) · [`Margin.Board.local_row`](../lean/Reserve.lean#L96) · [`Margin.Board.match_row`](../lean/Reserve.lean#L109) · [`Margin.Board.missing_average`](../lean/Reserve.lean#L136) · [`Margin.Board.price_eq`](../lean/Reserve.lean#L151) · [`Margin.Board.rowGain_pos`](../lean/Reserve.lean#L164) · [`Margin.Board.price_lower`](../lean/Reserve.lean#L167) · [`Margin.Board.row_product`](../lean/Reserve.lean#L176)

### [SparseEdges](../lean/SparseEdges.lean)

Sections 4 and 6. Choosing and charging a weighted forest.

[`Margin.Sparse.mem_nodes`](../lean/SparseEdges.lean#L29) · [`Margin.Sparse.incident`](../lean/SparseEdges.lean#L32) · [`Margin.Sparse.nodes_mono`](../lean/SparseEdges.lean#L35) · [`Margin.Sparse.nodes_union`](../lean/SparseEdges.lean#L40) · [`Margin.Sparse.down`](../lean/SparseEdges.lean#L43) · [`Margin.Sparse.degree_le`](../lean/SparseEdges.lean#L46) · [`Margin.Sparse.leaf`](../lean/SparseEdges.lean#L62) · [`Margin.Sparse.peel`](../lean/SparseEdges.lean#L81) · [`Margin.Sparse.merge`](../lean/SparseEdges.lean#L90) · [`Margin.Sparse.blocked`](../lean/SparseEdges.lean#L114) · [`Margin.Sparse.extend`](../lean/SparseEdges.lean#L142) · [`Margin.Sparse.largest`](../lean/SparseEdges.lean#L164)

### [FractionalForest](../lean/FractionalForest.lean)

Sections 4 and 6. Choosing and charging a weighted forest.

[`Margin.Sparse.rank`](../lean/FractionalForest.lean#L23) · [`Margin.Sparse.greedy`](../lean/FractionalForest.lean#L64)

### [ForestCharge](../lean/ForestCharge.lean)

Sections 4 and 6. Choosing and charging a weighted forest.

[`ForestCharge.square_sum`](../lean/ForestCharge.lean#L19) · [`ForestCharge.abel_bound`](../lean/ForestCharge.lean#L60) · [`ForestCharge.prefix_gain`](../lean/ForestCharge.lean#L73)

### [LargeMargin](../lean/LargeMargin.lean)

Sections 4 and 6. Choosing and charging a weighted forest.

[`LargeMargin.log_gap`](../lean/LargeMargin.lean#L21) · [`LargeMargin.tangent`](../lean/LargeMargin.lean#L35) · [`LargeMargin.product_lower`](../lean/LargeMargin.lean#L87) · [`LargeMargin.reserve`](../lean/LargeMargin.lean#L98) · [`LargeMargin.total_charge`](../lean/LargeMargin.lean#L119) · [`LargeMargin.threshold_iff`](../lean/LargeMargin.lean#L139) · [`LargeMargin.large_row`](../lean/LargeMargin.lean#L155) · [`LargeMargin.chord`](../lean/LargeMargin.lean#L177) · [`LargeMargin.small_floor`](../lean/LargeMargin.lean#L193) · [`LargeMargin.small_charge`](../lean/LargeMargin.lean#L213) · [`LargeMargin.small_row`](../lean/LargeMargin.lean#L226)

### [Interpolation](../lean/Interpolation.lean)

Section 3. Logarithmic interpolation and Stirling differences.

[`Margin.Board.slope_eq`](../lean/Interpolation.lean#L30) · [`Margin.Board.slope_anti`](../lean/Interpolation.lean#L44) · [`Margin.Board.p_lt`](../lean/Interpolation.lean#L51) · [`Margin.Board.p_total`](../lean/Interpolation.lean#L54) · [`Margin.Board.part_lt`](../lean/Interpolation.lean#L57) · [`Margin.Board.score_support`](../lean/Interpolation.lean#L61) · [`Margin.Board.supporting`](../lean/Interpolation.lean#L81) · [`Margin.Board.log_g`](../lean/Interpolation.lean#L88) · [`Margin.Board.log_correction`](../lean/Interpolation.lean#L95) · [`Margin.Board.minorant`](../lean/Interpolation.lean#L107) · [`Margin.Board.F_at`](../lean/Interpolation.lean#L115) · [`Margin.Board.F_zero`](../lean/Interpolation.lean#L119) · [`Margin.Board.F_full`](../lean/Interpolation.lean#L122) · [`Margin.Board.cost_zero`](../lean/Interpolation.lean#L125) · [`Margin.Board.cost_full`](../lean/Interpolation.lean#L128) · [`Margin.Board.one_aux`](../lean/Interpolation.lean#L131) · [`Margin.Board.cost_one`](../lean/Interpolation.lean#L152)

### [StirlingTerms](../lean/StirlingTerms.lean)

Section 3. Logarithmic interpolation and Stirling differences.

[`Margin.Rem.low'`](../lean/StirlingTerms.lean#L25) · [`Margin.Rem.high'`](../lean/StirlingTerms.lean#L35) · [`Margin.Rem.low_pos`](../lean/StirlingTerms.lean#L45) · [`Margin.Rem.high_pos`](../lean/StirlingTerms.lean#L59) · [`Margin.Rem.hasD`](../lean/StirlingTerms.lean#L81) · [`Margin.Rem.hasD₁`](../lean/StirlingTerms.lean#L92) · [`Margin.Rem.D₁_neg`](../lean/StirlingTerms.lean#L103) · [`Margin.Rem.J_pos`](../lean/StirlingTerms.lean#L111) · [`Margin.Rem.J_eq`](../lean/StirlingTerms.lean#L120) · [`Margin.Rem.J_desc`](../lean/StirlingTerms.lean#L125) · [`Margin.Rem.hasU`](../lean/StirlingTerms.lean#L149) · [`Margin.Rem.hasV`](../lean/StirlingTerms.lean#L157) · [`Margin.Rem.W_lt`](../lean/StirlingTerms.lean#L165) · [`Margin.Rem.log_scale`](../lean/StirlingTerms.lean#L172) · [`Margin.Rem.D_anti`](../lean/StirlingTerms.lean#L179) · [`Margin.Rem.U_le`](../lean/StirlingTerms.lean#L186) · [`Margin.Rem.mono_V`](../lean/StirlingTerms.lean#L194) · [`Margin.Rem.mono_U`](../lean/StirlingTerms.lean#L205)

### [StirlingScale](../lean/StirlingScale.lean)

Section 3. Logarithmic interpolation and Stirling differences.

[`Margin.Rem.shift`](../lean/StirlingScale.lean#L20) · [`Margin.Rem.diff`](../lean/StirlingScale.lean#L24) · [`Margin.Rem.eq_U`](../lean/StirlingScale.lean#L28) · [`Margin.Rem.nat_limit`](../lean/StirlingScale.lean#L35) · [`Margin.Rem.log_offset`](../lean/StirlingScale.lean#L46) · [`Margin.Rem.shift_limit`](../lean/StirlingScale.lean#L65) · [`Margin.Rem.U_limit`](../lean/StirlingScale.lean#L78) · [`Margin.Rem.R_le`](../lean/StirlingScale.lean#L83) · [`Margin.Rem.R_nonneg`](../lean/StirlingScale.lean#L93)

### [ContinuousMass](../lean/ContinuousMass.lean)

Section 3. Logarithmic interpolation and Stirling differences.

[`Margin.Board.shape_nat`](../lean/ContinuousMass.lean#L22) · [`Margin.Board.smooth_at`](../lean/ContinuousMass.lean#L32) · [`Margin.Board.smooth_eq`](../lean/ContinuousMass.lean#L36) · [`Margin.Board.smooth_mono`](../lean/ContinuousMass.lean#L44) · [`Margin.Board.interp_upper`](../lean/ContinuousMass.lean#L64) · [`Margin.Board.F_le`](../lean/ContinuousMass.lean#L81) · [`Margin.Board.cost_le`](../lean/ContinuousMass.lean#L100)

### [PoissonBend](../lean/PoissonBend.lean)

Section 6. Poisson comparison, piecewise convexity and truncation.

[`Margin.Poisson.has_link`](../lean/PoissonBend.lean#L30) · [`Margin.Poisson.has_link₁`](../lean/PoissonBend.lean#L35) · [`Margin.Poisson.has_path`](../lean/PoissonBend.lean#L44) · [`Margin.Poisson.has_path₁`](../lean/PoissonBend.lean#L48) · [`Margin.Poisson.telescope`](../lean/PoissonBend.lean#L52) · [`Margin.Poisson.has_E`](../lean/PoissonBend.lean#L75) · [`Margin.Poisson.has_E₁`](../lean/PoissonBend.lean#L82) · [`Margin.Poisson.E₂_nonneg`](../lean/PoissonBend.lean#L91) · [`Margin.Poisson.has_E₂`](../lean/PoissonBend.lean#L99) · [`Margin.Poisson.E_convex`](../lean/PoissonBend.lean#L103) · [`Margin.Poisson.path_succ`](../lean/PoissonBend.lean#L127) · [`Margin.Poisson.path_eq`](../lean/PoissonBend.lean#L130) · [`Margin.Poisson.endpoint`](../lean/PoissonBend.lean#L141) · [`Margin.Poisson.E_join`](../lean/PoissonBend.lean#L148) · [`Margin.Poisson.first`](../lean/PoissonBend.lean#L153) · [`Margin.Poisson.endpoint_le`](../lean/PoissonBend.lean#L162) · [`Margin.Poisson.E_le`](../lean/PoissonBend.lean#L178)

### [Grid](../lean/Grid.lean)

Sections 6–7. Grid inequality and Table 1.

[`OrderFour.integer_bounds`](../lean/Grid.lean#L38) · [`OrderFour.rows_checked`](../lean/Grid.lean#L54) · [`OrderFour.log_power_bound`](../lean/Grid.lean#L61) · [`OrderFour.log_e_bounds`](../lean/Grid.lean#L72) · [`OrderFour.convert_bounds`](../lean/Grid.lean#L82) · [`OrderFour.L_bounds`](../lean/Grid.lean#L99) · [`OrderFour.checked_row`](../lean/Grid.lean#L107) · [`OrderFour.gridTerm_bound`](../lean/Grid.lean#L123)

### [PoissonCost](../lean/PoissonCost.lean)

Section 6. Poisson comparison, piecewise convexity and truncation.

[`Margin.Poisson.P_at`](../lean/PoissonCost.lean#L24) · [`Margin.Poisson.piece_end`](../lean/PoissonCost.lean#L28) · [`Margin.Poisson.P_eq`](../lean/PoissonCost.lean#L33) · [`Margin.Poisson.F_eq`](../lean/PoissonCost.lean#L39) · [`Margin.Poisson.log_g_eq`](../lean/PoissonCost.lean#L52) · [`Margin.Poisson.log_g_lt`](../lean/PoissonCost.lean#L56) · [`Margin.Poisson.log_g_upper`](../lean/PoissonCost.lean#L65) · [`Margin.Poisson.cost_le_P`](../lean/PoissonCost.lean#L77) · [`Margin.Poisson.L_succ`](../lean/PoissonCost.lean#L89) · [`Margin.Poisson.L_step`](../lean/PoissonCost.lean#L95) · [`Margin.Poisson.L_mono`](../lean/PoissonCost.lean#L107) · [`Margin.Poisson.L_le`](../lean/PoissonCost.lean#L109)

### [RowCurve](../lean/RowCurve.lean)

Section 6. Poisson comparison, piecewise convexity and truncation.

[`Margin.Poisson.has_piece`](../lean/RowCurve.lean#L27) · [`Margin.Poisson.has_weight`](../lean/RowCurve.lean#L35) · [`Margin.Poisson.has_H`](../lean/RowCurve.lean#L41) · [`Margin.Poisson.has_H₁`](../lean/RowCurve.lean#L44) · [`Margin.Poisson.tangent`](../lean/RowCurve.lean#L53) · [`Margin.Poisson.H₂_pos`](../lean/RowCurve.lean#L61) · [`Margin.Poisson.H_convex`](../lean/RowCurve.lean#L70) · [`Margin.Poisson.G_zero`](../lean/RowCurve.lean#L90) · [`Margin.Poisson.G_grid`](../lean/RowCurve.lean#L92) · [`Margin.Poisson.G_H`](../lean/RowCurve.lean#L96) · [`Margin.Poisson.G_convex`](../lean/RowCurve.lean#L104) · [`Margin.Poisson.G_trunc`](../lean/RowCurve.lean#L120) · [`Margin.Poisson.G_small`](../lean/RowCurve.lean#L135) · [`Margin.Poisson.G_corner`](../lean/RowCurve.lean#L159)

### [SimplexRows](../lean/SimplexRows.lean)

Section 6. Poisson comparison, piecewise convexity and truncation.

[`Margin.Poisson.grid_point`](../lean/SimplexRows.lean#L20) · [`Margin.Poisson.upper_point`](../lean/SimplexRows.lean#L23) · [`Margin.Poisson.vertices`](../lean/SimplexRows.lean#L29) · [`Margin.Poisson.truncated`](../lean/SimplexRows.lean#L84) · [`Margin.Poisson.mem_free`](../lean/SimplexRows.lean#L107) · [`Margin.Poisson.all_grid`](../lean/SimplexRows.lean#L111) · [`Margin.Poisson.move`](../lean/SimplexRows.lean#L130) · [`Margin.Poisson.simplex`](../lean/SimplexRows.lean#L174)

### [RowScore](../lean/RowScore.lean)

Section 6. Poisson comparison, piecewise convexity and truncation.

[`Margin.Board.S_pure`](../lean/RowScore.lean#L23)

### [SelectForest](../lean/SelectForest.lean)

Sections 4 and 6. Choosing and charging a weighted forest.

[`Margin.Board.x_nonneg`](../lean/SelectForest.lean#L23) · [`Margin.Board.x_le`](../lean/SelectForest.lean#L26) · [`Margin.Board.x_rows`](../lean/SelectForest.lean#L29) · [`Margin.Board.x_cols`](../lean/SelectForest.lean#L33) · [`Margin.Board.nodes_eq`](../lean/SelectForest.lean#L37) · [`Margin.Board.inside_box`](../lean/SelectForest.lean#L42) · [`Margin.Board.fractional`](../lean/SelectForest.lean#L46) · [`Margin.Board.select`](../lean/SelectForest.lean#L63) · [`Margin.Board.away_prod`](../lean/SelectForest.lean#L77) · [`Margin.Board.V_le`](../lean/SelectForest.lean#L120) · [`Margin.Board.total_V`](../lean/SelectForest.lean#L129) · [`Margin.Board.g_pi`](../lean/SelectForest.lean#L142) · [`Margin.Board.large_row`](../lean/SelectForest.lean#L157)

### [CycleSix](../lean/CycleSix.lean)

Section 5. Choice of a cycle and the cases of order three.

[`Margin.Three.box_le`](../lean/CycleSix.lean#L19) · [`Margin.Three.four_le`](../lean/CycleSix.lean#L27) · [`Margin.Three.weak`](../lean/CycleSix.lean#L33) · [`Margin.Three.cycle`](../lean/CycleSix.lean#L48) · [`Margin.Three.reserve`](../lean/CycleSix.lean#L65) · [`Margin.Three.neighbor`](../lean/CycleSix.lean#L88) · [`Margin.Three.diag_card`](../lean/CycleSix.lean#L107) · [`Margin.Three.diag_nodes`](../lean/CycleSix.lean#L111) · [`Margin.Three.sum_nodes`](../lean/CycleSix.lean#L127) · [`Margin.Three.least_three`](../lean/CycleSix.lean#L154) · [`Margin.Three.third`](../lean/CycleSix.lean#L176) · [`Margin.Three.cut`](../lean/CycleSix.lean#L191)

### [CrossEquality](../lean/CrossEquality.lean)

Section 10. Consequences of the doubled-order input.

[`Margin.Cross.mixed`](../lean/CrossEquality.lean#L27) · [`Margin.Cross.gap_of_double`](../lean/CrossEquality.lean#L35) · [`Margin.Cross.equality_of_double`](../lean/CrossEquality.lean#L42) · [`Margin.Cross.coefficient_of_double`](../lean/CrossEquality.lean#L52) · [`Margin.Cross.evaluation_of_double`](../lean/CrossEquality.lean#L59)

### [HyperAtoms](../lean/HyperAtoms.lean)

Sections 4–5. Mass bounds and the small-fraction case.

[`Margin.Atom.nonneg`](../lean/HyperAtoms.lean#L25) · [`Margin.Atom.total`](../lean/HyperAtoms.lean#L29) · [`Margin.Atom.reflect`](../lean/HyperAtoms.lean#L39) · [`Margin.Atom.choose_swap`](../lean/HyperAtoms.lean#L44) · [`Margin.Atom.transpose`](../lean/HyperAtoms.lean#L53) · [`Margin.Atom.ratio_step`](../lean/HyperAtoms.lean#L69) · [`Margin.Atom.sample_le`](../lean/HyperAtoms.lean#L78) · [`Margin.Atom.sample_lt`](../lean/HyperAtoms.lean#L93) · [`Margin.Atom.h_zero`](../lean/HyperAtoms.lean#L109) · [`Margin.Atom.h_zero_lt`](../lean/HyperAtoms.lean#L114) · [`Margin.Atom.mixed_lt`](../lean/HyperAtoms.lean#L120) · [`Margin.Atom.two_denom`](../lean/HyperAtoms.lean#L135) · [`Margin.Atom.mass_one`](../lean/HyperAtoms.lean#L141) · [`Margin.Atom.mass_one_le`](../lean/HyperAtoms.lean#L147) · [`Margin.Atom.mass_two_le`](../lean/HyperAtoms.lean#L156) · [`Margin.Atom.one_one`](../lean/HyperAtoms.lean#L166) · [`Margin.Atom.one_le`](../lean/HyperAtoms.lean#L168) · [`Margin.Atom.one_le_half`](../lean/HyperAtoms.lean#L177)

### [AdjacentPeak](../lean/AdjacentPeak.lean)

Sections 4–5. Mass bounds and the small-fraction case.

[`Margin.Atom.recurrence`](../lean/AdjacentPeak.lean#L22) · [`Margin.Atom.left`](../lean/AdjacentPeak.lean#L39) · [`Margin.Atom.right`](../lean/AdjacentPeak.lean#L52) · [`Margin.Atom.three`](../lean/AdjacentPeak.lean#L58) · [`Margin.Atom.f_mono`](../lean/AdjacentPeak.lean#L80) · [`Margin.Atom.product`](../lean/AdjacentPeak.lean#L85) · [`Margin.Atom.via_product`](../lean/AdjacentPeak.lean#L89) · [`Margin.Atom.via_back`](../lean/AdjacentPeak.lean#L96) · [`Margin.Atom.via_ahead`](../lean/AdjacentPeak.lean#L106) · [`Margin.Atom.mechanism`](../lean/AdjacentPeak.lean#L117) · [`Margin.Atom.small_peak`](../lean/AdjacentPeak.lean#L158) · [`Margin.Atom.by_min`](../lean/AdjacentPeak.lean#L176)

### [ThreeChoice](../lean/ThreeChoice.lean)

Section 5. Choice of a cycle and the cases of order three.

[`Margin.Three.card_other`](../lean/ThreeChoice.lean#L20) · [`Margin.Three.upper`](../lean/ThreeChoice.lean#L24) · [`Margin.Three.other`](../lean/ThreeChoice.lean#L35) · [`Margin.Three.zero_choice`](../lean/ThreeChoice.lean#L43) · [`Margin.Three.below`](../lean/ThreeChoice.lean#L62) · [`Margin.Three.tied`](../lean/ThreeChoice.lean#L69) · [`Margin.Three.select`](../lean/ThreeChoice.lean#L106) · [`Margin.Three.Choice.strict`](../lean/ThreeChoice.lean#L124)

### [ThreePeaks](../lean/ThreePeaks.lean)

Section 5. Choice of a cycle and the cases of order three.

[`Margin.Three.cap_anti`](../lean/ThreePeaks.lean#L23) · [`Margin.Three.cap_pos`](../lean/ThreePeaks.lean#L26) · [`Margin.Three.cap_third`](../lean/ThreePeaks.lean#L30) · [`Margin.Three.via_sq`](../lean/ThreePeaks.lean#L36) · [`Margin.Three.floor`](../lean/ThreePeaks.lean#L43) · [`Margin.Three.ratio_cube`](../lean/ThreePeaks.lean#L47) · [`Margin.Three.two`](../lean/ThreePeaks.lean#L63) · [`Margin.Three.atom_bound`](../lean/ThreePeaks.lean#L83) · [`Margin.Three.free_edge`](../lean/ThreePeaks.lean#L106) · [`Margin.Three.strict_gain`](../lean/ThreePeaks.lean#L111) · [`Margin.Three.cost_one_row`](../lean/ThreePeaks.lean#L131) · [`Margin.Three.one_cost_lt`](../lean/ThreePeaks.lean#L151) · [`Margin.Three.one_gain`](../lean/ThreePeaks.lean#L171) · [`Margin.Three.tiny`](../lean/ThreePeaks.lean#L194)

### [FourOrbits](../lean/FourOrbits.lean)

Section 7. Exceptional matrices, orbit counts and minima.

[`Margin.Orbit.all4_iff`](../lean/FourOrbits.lean#L20) · [`Margin.Orbit.covered_codes`](../lean/FourOrbits.lean#L42) · [`Margin.Orbit.from_codes`](../lean/FourOrbits.lean#L46) · [`Margin.Orbit.get`](../lean/FourOrbits.lean#L71) · [`Margin.Orbit.advance`](../lean/FourOrbits.lean#L88) · [`Margin.Orbit.zero`](../lean/FourOrbits.lean#L105) · [`Margin.Orbit.next`](../lean/FourOrbits.lean#L110) · [`Margin.Orbit.reindex`](../lean/FourOrbits.lean#L136) · [`Margin.Orbit.eq_Z`](../lean/FourOrbits.lean#L145) · [`Margin.Orbit.classify`](../lean/FourOrbits.lean#L160)

### [LowerSums](../lean/LowerSums.lean)

Section 7. Exceptional matrices, orbit counts and minima.

[`Margin.Orbit.weight_frac`](../lean/LowerSums.lean#L29) · [`Margin.Orbit.rounded_le`](../lean/LowerSums.lean#L33) · [`Margin.Orbit.lower_bound`](../lean/LowerSums.lean#L47) · [`Margin.Orbit.lower_sum`](../lean/LowerSums.lean#L64) · [`Margin.Orbit.target_gt`](../lean/LowerSums.lean#L74) · [`Margin.Orbit.valid_iff`](../lean/LowerSums.lean#L97) · [`Margin.Orbit.term_eq`](../lean/LowerSums.lean#L104) · [`Margin.Orbit.sufficient_bound`](../lean/LowerSums.lean#L119) · [`Margin.Orbit.sound`](../lean/LowerSums.lean#L127)

### [SmallSide](../lean/SmallSide.lean)

Sections 4–5. Mass bounds and the small-fraction case.

[`Margin.Board.dist_eq`](../lean/SmallSide.lean#L20) · [`Margin.Board.one_per_row`](../lean/SmallSide.lean#L26) · [`Margin.Board.row_pick`](../lean/SmallSide.lean#L41) · [`Margin.Board.split_small`](../lean/SmallSide.lean#L56) · [`Margin.Board.gain_log`](../lean/SmallSide.lean#L81) · [`Margin.Board.small_gain`](../lean/SmallSide.lean#L89) · [`Margin.Board.small_row`](../lean/SmallSide.lean#L97)

### [OrderThree](../lean/OrderThree.lean)

Section 5. Choice of a cycle and the cases of order three.

[`Margin.Three.corners_valid`](../lean/OrderThree.lean#L34) · [`Margin.Three.constant_case`](../lean/OrderThree.lean#L36) · [`Margin.Three.sixth`](../lean/OrderThree.lean#L53)

### [DyadicLogs](../lean/DyadicLogs.lean)

Section 7. Directed logarithm bounds, affine estimates and exceptional scores.

[`Margin.LogBox.checked`](../lean/DyadicLogs.lean#L51) · [`Margin.LogBox.C_pos`](../lean/DyadicLogs.lean#L54) · [`Margin.LogBox.d_pos`](../lean/DyadicLogs.lean#L56) · [`Margin.LogBox.maintains`](../lean/DyadicLogs.lean#L60) · [`Margin.LogBox.step_bound`](../lean/DyadicLogs.lean#L72) · [`Margin.LogBox.bits_bound`](../lean/DyadicLogs.lean#L107) · [`Margin.LogBox.mantissa_eq`](../lean/DyadicLogs.lean#L129) · [`Margin.LogBox.coarse_bounds`](../lean/DyadicLogs.lean#L136) · [`Margin.LogBox.unit_pos`](../lean/DyadicLogs.lean#L167) · [`Margin.LogBox.lf_eq`](../lean/DyadicLogs.lean#L170) · [`Margin.LogBox.lg_bound`](../lean/DyadicLogs.lean#L176) · [`Margin.LogBox.lf_bound`](../lean/DyadicLogs.lean#L183) · [`Margin.LogBox.choose_bound`](../lean/DyadicLogs.lean#L199)

### [AffineRows](../lean/AffineRows.lean)

Section 7. Directed logarithm bounds, affine estimates and exceptional scores.

[`Margin.LogBox.sweep_1`](../lean/AffineRows.lean#L61) · [`Margin.LogBox.sweep_2`](../lean/AffineRows.lean#L62) · [`Margin.LogBox.sweep_3`](../lean/AffineRows.lean#L63) · [`Margin.LogBox.sweep_4`](../lean/AffineRows.lean#L64) · [`Margin.LogBox.sweep_5`](../lean/AffineRows.lean#L65) · [`Margin.LogBox.sweep_6`](../lean/AffineRows.lean#L66) · [`Margin.LogBox.sweep_7`](../lean/AffineRows.lean#L67) · [`Margin.LogBox.sweep_8`](../lean/AffineRows.lean#L68) · [`Margin.LogBox.sweep_9`](../lean/AffineRows.lean#L69) · [`Margin.LogBox.sweep_10`](../lean/AffineRows.lean#L70) · [`Margin.LogBox.sweep_11`](../lean/AffineRows.lean#L71) · [`Margin.LogBox.swept`](../lean/AffineRows.lean#L75) · [`Margin.LogBox.six`](../lean/AffineRows.lean#L110) · [`Margin.LogBox.getRow`](../lean/AffineRows.lean#L115)

### [ExceptionRows](../lean/ExceptionRows.lean)

Section 7. Directed logarithm bounds, affine estimates and exceptional scores.

[`OrderFour.table`](../lean/ExceptionRows.lean#L23) · [`OrderFour.parameter_iff`](../lean/ExceptionRows.lean#L30) · [`OrderFour.another`](../lean/ExceptionRows.lean#L35)

### [FiniteWeights](../lean/FiniteWeights.lean)

Section 7. Directed logarithm bounds, affine estimates and exceptional scores.

[`Margin.LogBox.entropy_eq`](../lean/FiniteWeights.lean#L20) · [`Margin.LogBox.part_eq`](../lean/FiniteWeights.lean#L29) · [`Margin.LogBox.F_blend`](../lean/FiniteWeights.lean#L51) · [`Margin.LogBox.g_entropy`](../lean/FiniteWeights.lean#L63) · [`Margin.LogBox.cost_blend`](../lean/FiniteWeights.lean#L67) · [`Margin.LogBox.blend_le`](../lean/FiniteWeights.lean#L72) · [`Margin.LogBox.entropy_bounds`](../lean/FiniteWeights.lean#L85) · [`Margin.LogBox.base_le`](../lean/FiniteWeights.lean#L100) · [`Margin.LogBox.rate_le`](../lean/FiniteWeights.lean#L108) · [`Margin.LogBox.line`](../lean/FiniteWeights.lean#L124) · [`Margin.LogBox.S_regular`](../lean/FiniteWeights.lean#L136) · [`Margin.LogBox.upper`](../lean/FiniteWeights.lean#L151) · [`Margin.LogBox.S_six`](../lean/FiniteWeights.lean#L166) · [`Margin.LogBox.identify`](../lean/FiniteWeights.lean#L199) · [`Margin.LogBox.pure_or_lt`](../lean/FiniteWeights.lean#L210) · [`Margin.LogBox.pure_dvd`](../lean/FiniteWeights.lean#L218) · [`Margin.LogBox.negative`](../lean/FiniteWeights.lean#L230)

### [OrbitLayers](../lean/OrbitLayers.lean)

Section 7. Exceptional matrices, orbit counts and minima.

[`Margin.Orbit.cover0`](../lean/OrbitLayers.lean#L16) · [`Margin.Orbit.checked0`](../lean/OrbitLayers.lean#L29) · [`Margin.Orbit.cover1`](../lean/OrbitLayers.lean#L31) · [`Margin.Orbit.checked1`](../lean/OrbitLayers.lean#L45) · [`Margin.Orbit.cover2`](../lean/OrbitLayers.lean#L47) · [`Margin.Orbit.checked2`](../lean/OrbitLayers.lean#L86) · [`Margin.Orbit.cover3`](../lean/OrbitLayers.lean#L88) · [`Margin.Orbit.checked3`](../lean/OrbitLayers.lean#L177) · [`Margin.Orbit.cover4`](../lean/OrbitLayers.lean#L179) · [`Margin.Orbit.checked4`](../lean/OrbitLayers.lean#L470) · [`Margin.Orbit.cover5`](../lean/OrbitLayers.lean#L472)

### [OrbitSplits](../lean/OrbitSplits.lean)

Section 7. Exceptional matrices, orbit counts and minima.

[`Margin.Orbit.sufficient4`](../lean/OrbitSplits.lean#L22) · [`Margin.Orbit.sufficient6`](../lean/OrbitSplits.lean#L65) · [`Margin.Orbit.sufficient9`](../lean/OrbitSplits.lean#L134) · [`Margin.Orbit.sufficient8`](../lean/OrbitSplits.lean#L602) · [`Margin.Orbit.sufficient12`](../lean/OrbitSplits.lean#L1906) · [`Margin.Orbit.sufficient10`](../lean/OrbitSplits.lean#L3392)

### [UpperSums](../lean/UpperSums.lean)

Section 7. Exceptional matrices, orbit counts and minima.

[`Margin.Orbit.from_layers`](../lean/UpperSums.lean#L24) · [`Margin.Orbit.covers_layers`](../lean/UpperSums.lean#L39) · [`Margin.Orbit.exact_term`](../lean/UpperSums.lean#L51) · [`Margin.Orbit.all_splits`](../lean/UpperSums.lean#L73) · [`Margin.Orbit.exact_sum`](../lean/UpperSums.lean#L91) · [`Margin.Orbit.attained`](../lean/UpperSums.lean#L114) · [`Margin.Orbit.least_of_list`](../lean/UpperSums.lean#L121) · [`Margin.Orbit.witness4`](../lean/UpperSums.lean#L132) · [`Margin.Orbit.witness6`](../lean/UpperSums.lean#L137) · [`Margin.Orbit.witness9`](../lean/UpperSums.lean#L142) · [`Margin.Orbit.witness8`](../lean/UpperSums.lean#L150) · [`Margin.Orbit.witness12`](../lean/UpperSums.lean#L155) · [`Margin.Orbit.witness10`](../lean/UpperSums.lean#L161)

### [OrderFourCases](../lean/OrderFourCases.lean)

Section 7. Exceptional matrices, orbit counts and minima.

[`Margin.Orbit.exceptional`](../lean/OrderFourCases.lean#L18) · [`Margin.Orbit.row_lt`](../lean/OrderFourCases.lean#L38) · [`Margin.Orbit.alternative`](../lean/OrderFourCases.lean#L49)

### [HighRange](../lean/HighRange.lean)

Theorem 1.1. All margins in small orders and the explicit general range.

[`Margin.Board.round_bound`](../lean/HighRange.lean#L36)

### [TailLimit](../lean/TailLimit.lean)

Section 8. Eventual subadditivity and tail infima.

[`TailLimit.linear_bound`](../lean/TailLimit.lean#L23) · [`TailLimit.tail_limit`](../lean/TailLimit.lean#L47)

### [CoverLimit](../lean/CoverLimit.lean)

Section 8. Eventual subadditivity and tail infima.

[`Margin.tail_inf`](../lean/CoverLimit.lean#L19) · [`Margin.degree_exp`](../lean/CoverLimit.lean#L28)

### [Independent](../lean/Independent.lean)

Theorem 1.1. All margins in small orders and the explicit general range.

[`Margin.Independent.reflect`](../lean/Independent.lean#L26) · [`Margin.Independent.base_pos`](../lean/Independent.lean#L33) · [`Margin.Independent.half`](../lean/Independent.lean#L36) · [`Margin.Independent.Range.mono`](../lean/Independent.lean#L79) · [`Margin.Independent.root_power`](../lean/Independent.lean#L103)

### [Dilations](../lean/Dilations.lean)

Section 8. Dilation and the grouped doubling obstruction.

[`Margin.Independent.dilated`](../lean/Dilations.lean#L18)

### [DoubledCycle](../lean/DoubledCycle.lean)

Section 8. Dilation and the grouped doubling obstruction.

[`Margin.Cycle.step`](../lean/DoubledCycle.lean#L37) · [`Margin.Cycle.legal`](../lean/DoubledCycle.lean#L40) · [`Margin.Cycle.row`](../lean/DoubledCycle.lean#L46) · [`Margin.Cycle.column`](../lean/DoubledCycle.lean#L55) · [`Margin.Cycle.diagonal`](../lean/DoubledCycle.lean#L65) · [`Margin.Cycle.choice`](../lean/DoubledCycle.lean#L74) · [`Margin.Cycle.possibilities`](../lean/DoubledCycle.lean#L93) · [`Margin.Cycle.only_two`](../lean/DoubledCycle.lean#L104) · [`Margin.Cycle.margins`](../lean/DoubledCycle.lean#L121) · [`Margin.Cycle.pair_set`](../lean/DoubledCycle.lean#L126) · [`Margin.Cycle.values_first`](../lean/DoubledCycle.lean#L130) · [`Margin.Cycle.values_last`](../lean/DoubledCycle.lean#L134) · [`Margin.Cycle.values_goal`](../lean/DoubledCycle.lean#L138) · [`Margin.Cycle.weights`](../lean/DoubledCycle.lean#L142) · [`Margin.Cycle.normalized_terms`](../lean/DoubledCycle.lean#L149)

### [TiltNumerical](../lean/TiltNumerical.lean)

Section 9. Row estimates, labelled layers, transposition and numerical forms.

[`Margin.Tilt.support_mono`](../lean/TiltNumerical.lean#L30)

### [Channel](../lean/Channel.lean)

Appendix A. Paired bits, stability and the sign of the exchange.

[`Margin.Channel.eval_act`](../lean/Channel.lean#L32) · [`Margin.Channel.eval_kernel`](../lean/Channel.lean#L38) · [`Margin.Channel.halves`](../lean/Channel.lean#L43) · [`Margin.Channel.constant_link`](../lean/Channel.lean#L47) · [`Margin.Channel.at_zero`](../lean/Channel.lean#L64) · [`Margin.Channel.at_one`](../lean/Channel.lean#L69) · [`Margin.Channel.domination`](../lean/Channel.lean#L91) · [`Margin.Channel.link_eq`](../lean/Channel.lean#L110) · [`Margin.Channel.bounds`](../lean/Channel.lean#L114) · [`Margin.Channel.to_hard`](../lean/Channel.lean#L125) · [`Margin.Channel.positive`](../lean/Channel.lean#L134)

### [PortIdentity](../lean/PortIdentity.lean)

Appendix A. Paired bits, stability and the sign of the exchange.

[`Margin.Channel.vert`](../lean/PortIdentity.lean#L23) · [`Margin.Channel.mirror`](../lean/PortIdentity.lean#L25) · [`Margin.Channel.disk_link`](../lean/PortIdentity.lean#L39) · [`Margin.Channel.safe_perturb`](../lean/PortIdentity.lean#L59) · [`Margin.Channel.reduce_perturb`](../lean/PortIdentity.lean#L68) · [`Margin.Channel.continuous_perturb`](../lean/PortIdentity.lean#L82) · [`Margin.Channel.continuous_act`](../lean/PortIdentity.lean#L85)

### [ChannelAction](../lean/ChannelAction.lean)

Appendix A. Paired bits, stability and the sign of the exchange.

[`Margin.Channel.rotate`](../lean/ChannelAction.lean#L22) · [`Margin.Channel.release_rotate`](../lean/ChannelAction.lean#L31) · [`Margin.Channel.release_pair`](../lean/ChannelAction.lean#L42) · [`Margin.Channel.Safe.apply`](../lean/ChannelAction.lean#L62) · [`Margin.Channel.step`](../lean/ChannelAction.lean#L70) · [`Margin.Channel.contraction`](../lean/ChannelAction.lean#L86)

### [Panels](../lean/Panels.lean)

Appendix A. Paired bits, stability and the sign of the exchange.

[`Margin.Channel.Panel.close`](../lean/Panels.lean#L35) · [`Margin.Channel.Panel.mapped`](../lean/Panels.lean#L66) · [`Margin.Channel.Panel.zero_free`](../lean/Panels.lean#L70) · [`Margin.Channel.Panel.piece_pos`](../lean/Panels.lean#L82) · [`Margin.Channel.Panel.Z_pos`](../lean/Panels.lean#L88) · [`Margin.Channel.Panel.bi_piece`](../lean/Panels.lean#L93)

### [Influence](../lean/Influence.lean)

Appendix A. Local control of derivatives and short bypasses.

[`Margin.Channel.Panel.deg`](../lean/Influence.lean#L20) · [`Margin.Channel.Panel.section_bound`](../lean/Influence.lean#L50) · [`Margin.Channel.Panel.section_deriv`](../lean/Influence.lean#L54) · [`Margin.Channel.Panel.section_eval`](../lean/Influence.lean#L60) · [`Margin.Channel.Panel.ofReal`](../lean/Influence.lean#L70) · [`Margin.Channel.Panel.root_sum`](../lean/Influence.lean#L82) · [`Margin.Channel.Panel.control`](../lean/Influence.lean#L99) · [`Margin.Channel.Panel.slope_bound`](../lean/Influence.lean#L115) · [`Margin.Channel.Panel.smooth`](../lean/Influence.lean#L122) · [`Margin.Channel.Panel.real_rate`](../lean/Influence.lean#L139) · [`Margin.Channel.Panel.log_change`](../lean/Influence.lean#L145) · [`Margin.Channel.Panel.agree`](../lean/Influence.lean#L159)

### [ShellBound](../lean/ShellBound.lean)

Appendix A. Local control of derivatives and short bypasses.

[`Margin.Channel.UnitBox.put`](../lean/ShellBound.lean#L25) · [`Margin.Channel.schwarz`](../lean/ShellBound.lean#L29) · [`Margin.Channel.painted`](../lean/ShellBound.lean#L74) · [`Margin.Channel.varying`](../lean/ShellBound.lean#L83) · [`Margin.Channel.shade_bound`](../lean/ShellBound.lean#L98) · [`Margin.Channel.same_color`](../lean/ShellBound.lean#L106) · [`Margin.Channel.from_cuts`](../lean/ShellBound.lean#L113)

### [PortSum](../lean/PortSum.lean)

Appendix A. Paired bits, stability and the sign of the exchange.

[`Margin.Channel.reduce_one`](../lean/PortSum.lean#L17) · [`Margin.Channel.reduce_two`](../lean/PortSum.lean#L40) · [`Margin.Channel.peel`](../lean/PortSum.lean#L55) · [`Margin.Channel.expand_kernel`](../lean/PortSum.lean#L74) · [`Margin.Channel.sound_kernel`](../lean/PortSum.lean#L91)

### [PortMinors](../lean/PortMinors.lean)

Appendix A. Paired bits, stability and the sign of the exchange.

[`Margin.Channel.of_sound`](../lean/PortMinors.lean#L24) · [`Margin.Channel.release_sum`](../lean/PortMinors.lean#L34) · [`Margin.Channel.pin_repr`](../lean/PortMinors.lean#L51) · [`Margin.Channel.pinned`](../lean/PortMinors.lean#L65) · [`Margin.Channel.full_sub`](../lean/PortMinors.lean#L82) · [`Margin.Channel.zero_pin`](../lean/PortMinors.lean#L86) · [`Margin.Channel.total_ne`](../lean/PortMinors.lean#L91) · [`Margin.Channel.sound_sub`](../lean/PortMinors.lean#L101) · [`Margin.Channel.offset`](../lean/PortMinors.lean#L116) · [`Margin.Channel.adjacent`](../lean/PortMinors.lean#L122) · [`Margin.Channel.chain`](../lean/PortMinors.lean#L145) · [`Margin.Channel.opposite`](../lean/PortMinors.lean#L153)

### [ExchangeSign](../lean/ExchangeSign.lean)

Appendix A. Paired bits, stability and the sign of the exchange.

[`Margin.Channel.both`](../lean/ExchangeSign.lean#L25) · [`Margin.Channel.contract_pair`](../lean/ExchangeSign.lean#L52) · [`Margin.Channel.Mix.bin_pos`](../lean/ExchangeSign.lean#L82) · [`Margin.Channel.Mix.complete`](../lean/ExchangeSign.lean#L88) · [`Margin.Channel.Mix.by_pair`](../lean/ExchangeSign.lean#L92) · [`Margin.Channel.Mix.good`](../lean/ExchangeSign.lean#L105) · [`Margin.Channel.Mix.sign`](../lean/ExchangeSign.lean#L121) · [`Margin.Channel.Mix.sum_both`](../lean/ExchangeSign.lean#L133) · [`Margin.Channel.Mix.switching`](../lean/ExchangeSign.lean#L143)

### [Covers](../lean/Covers.lean)

Appendix A. Local control of derivatives and short bypasses.

[`Margin.Channel.Panel.over_open`](../lean/Covers.lean#L38) · [`Margin.Channel.Panel.valid_over`](../lean/Covers.lean#L53) · [`Margin.Channel.Panel.weight_eq`](../lean/Covers.lean#L70) · [`Margin.Channel.Panel.collect`](../lean/Covers.lean#L75) · [`Margin.Channel.Panel.total_zero`](../lean/Covers.lean#L79) · [`Margin.Channel.Panel.alone`](../lean/Covers.lean#L88) · [`Margin.Channel.Panel.regroup`](../lean/Covers.lean#L113) · [`Margin.Channel.Panel.paired`](../lean/Covers.lean#L124) · [`Margin.Channel.Panel.doubleSum`](../lean/Covers.lean#L133) · [`Margin.Channel.Panel.uncrossed`](../lean/Covers.lean#L139) · [`Margin.Channel.Panel.split_one`](../lean/Covers.lean#L146) · [`Margin.Channel.Panel.single`](../lean/Covers.lean#L155)

### [Patches](../lean/Patches.lean)

Appendix A. Local control of derivatives and short bypasses.

[`Margin.Channel.Panel.recover`](../lean/Patches.lean#L35) · [`Margin.Channel.Panel.outside`](../lean/Patches.lean#L60) · [`Margin.Channel.Panel.inside`](../lean/Patches.lean#L74) · [`Margin.Channel.Panel.change`](../lean/Patches.lean#L89) · [`Margin.Channel.Panel.interchange`](../lean/Patches.lean#L112) · [`Margin.Channel.Panel.other_update`](../lean/Patches.lean#L138) · [`Margin.Channel.Panel.Same.update`](../lean/Patches.lean#L146) · [`Margin.Channel.Panel.Shut.new`](../lean/Patches.lean#L156) · [`Margin.Channel.Panel.aligned`](../lean/Patches.lean#L168) · [`Margin.Channel.Panel.shut_paint`](../lean/Patches.lean#L178) · [`Margin.Channel.Panel.compare_local`](../lean/Patches.lean#L183)

### [Tracks](../lean/Tracks.lean)

Appendix A. Local control of derivatives and short bypasses.

[`Margin.Channel.Panel.end_append`](../lean/Tracks.lean#L39) · [`Margin.Channel.Panel.trace_append`](../lean/Tracks.lean#L44) · [`Margin.Channel.Panel.undo_length`](../lean/Tracks.lean#L48) · [`Margin.Channel.Panel.trace_length`](../lean/Tracks.lean#L51) · [`Margin.Channel.Panel.retreat`](../lean/Tracks.lean#L55) · [`Margin.Channel.Panel.end_injective`](../lean/Tracks.lean#L67) · [`Margin.Channel.Panel.visit`](../lean/Tracks.lean#L82) · [`Margin.Channel.Panel.orient`](../lean/Tracks.lean#L93) · [`Margin.Channel.Panel.cancel_step`](../lean/Tracks.lean#L101) · [`Margin.Channel.Panel.loop_hit`](../lean/Tracks.lean#L106) · [`Margin.Channel.Panel.transfer`](../lean/Tracks.lean#L120) · [`Margin.Channel.Panel.transport`](../lean/Tracks.lean#L148)

### [SheetRadius](../lean/SheetRadius.lean)

Appendix A. Local control of derivatives and short bypasses.

[`Margin.Channel.Panel.found`](../lean/SheetRadius.lean#L22) · [`Margin.Channel.Panel.truncated`](../lean/SheetRadius.lean#L27) · [`Margin.Channel.Panel.by_word`](../lean/SheetRadius.lean#L30) · [`Margin.Channel.Panel.source`](../lean/SheetRadius.lean#L33) · [`Margin.Channel.Panel.word_min`](../lean/SheetRadius.lean#L36) · [`Margin.Channel.Panel.neighbor`](../lean/SheetRadius.lean#L41) · [`Margin.Channel.Panel.shortest`](../lean/SheetRadius.lean#L58) · [`Margin.Channel.Panel.transfer_distance`](../lean/SheetRadius.lean#L66) · [`Margin.Channel.Panel.round_trip`](../lean/SheetRadius.lean#L70) · [`Margin.Channel.Panel.models`](../lean/SheetRadius.lean#L76) · [`Margin.Channel.Panel.across_root`](../lean/SheetRadius.lean#L92) · [`Margin.Channel.Panel.near_slope`](../lean/SheetRadius.lean#L102)

### [Defects](../lean/Defects.lean)

Appendix A. Local control of derivatives and short bypasses.

[`Margin.Channel.Panel.short`](../lean/Defects.lean#L25) · [`Margin.Channel.Panel.local0`](../lean/Defects.lean#L46) · [`Margin.Channel.Panel.flaw0`](../lean/Defects.lean#L50) · [`Margin.Channel.Panel.at_fault`](../lean/Defects.lean#L54) · [`Margin.Channel.Panel.penalty0`](../lean/Defects.lean#L63) · [`Margin.Channel.Panel.penalty1`](../lean/Defects.lean#L67) · [`Margin.Channel.Panel.penalty_sum`](../lean/Defects.lean#L75) · [`Margin.Channel.Panel.find_trace`](../lean/Defects.lean#L85) · [`Margin.Channel.Panel.norm0`](../lean/Defects.lean#L98) · [`Margin.Channel.Panel.ceiling0`](../lean/Defects.lean#L104) · [`Margin.Channel.Panel.compare_flow`](../lean/Defects.lean#L108) · [`Margin.Channel.Panel.means`](../lean/Defects.lean#L136) · [`Margin.Channel.Panel.gradient_derivative`](../lean/Defects.lean#L156) · [`Margin.Channel.Panel.start`](../lean/Defects.lean#L165) · [`Margin.Channel.Panel.gradient_gap`](../lean/Defects.lean#L170) · [`Margin.Channel.Panel.integrate`](../lean/Defects.lean#L177) · [`Margin.Channel.Panel.pressure_gap`](../lean/Defects.lean#L188)

### [SparseSwitch](../lean/SparseSwitch.lean)

Appendix A. Separated exchanges and the upper estimate.

[`Margin.Channel.Panel.near_twice`](../lean/SparseSwitch.lean#L26) · [`Margin.Channel.Panel.fits_id`](../lean/SparseSwitch.lean#L29) · [`Margin.Channel.Panel.tune_bound`](../lean/SparseSwitch.lean#L44) · [`Margin.Channel.Panel.tune_fixed`](../lean/SparseSwitch.lean#L52) · [`Margin.Channel.Panel.speed_gap`](../lean/SparseSwitch.lean#L69) · [`Margin.Channel.Panel.speed_eq`](../lean/SparseSwitch.lean#L91) · [`Margin.Channel.Panel.off`](../lean/SparseSwitch.lean#L108) · [`Margin.Channel.Panel.on`](../lean/SparseSwitch.lean#L120) · [`Margin.Channel.Panel.compare_steps`](../lean/SparseSwitch.lean#L124) · [`Margin.Channel.Panel.one_cost`](../lean/SparseSwitch.lean#L133) · [`Margin.Channel.Panel.sparse_cost`](../lean/SparseSwitch.lean#L153) · [`Margin.Channel.Panel.price`](../lean/SparseSwitch.lean#L167)

### [BreakingLoops](../lean/BreakingLoops.lean)

Appendix A. Separated exchanges and the upper estimate.

[`Margin.Channel.Panel.under`](../lean/BreakingLoops.lean#L22) · [`Margin.Channel.Panel.untouched`](../lean/BreakingLoops.lean#L33) · [`Margin.Channel.Panel.blocks`](../lean/BreakingLoops.lean#L47) · [`Margin.Channel.Panel.no_gain`](../lean/BreakingLoops.lean#L71) · [`Margin.Channel.Panel.lost`](../lean/BreakingLoops.lean#L81) · [`Margin.Channel.Panel.drop`](../lean/BreakingLoops.lean#L97) · [`Margin.Channel.Panel.small`](../lean/BreakingLoops.lean#L117) · [`Margin.Channel.Panel.start_cost`](../lean/BreakingLoops.lean#L122) · [`Margin.Channel.Panel.cost0`](../lean/BreakingLoops.lean#L132)

### [SparsePacking](../lean/SparsePacking.lean)

Appendix A. Separated exchanges and the upper estimate.

[`Margin.Channel.Panel.return_radius`](../lean/SparsePacking.lean#L22) · [`Margin.Channel.Panel.grow`](../lean/SparsePacking.lean#L27) · [`Margin.Channel.Panel.maximal_set`](../lean/SparsePacking.lean#L41) · [`Margin.Channel.Panel.cost_factor`](../lean/SparsePacking.lean#L65) · [`Margin.Channel.Panel.packing`](../lean/SparsePacking.lean#L68)

### [UpperCover](../lean/UpperCover.lean)

Appendix A. Separated exchanges and the upper estimate.

[`Margin.Channel.Panel.descend`](../lean/UpperCover.lean#L22) · [`Margin.Channel.Panel.small_power`](../lean/UpperCover.lean#L49) · [`Margin.Channel.Panel.sparse_cover`](../lean/UpperCover.lean#L55)

### [SheetSwitch](../lean/SheetSwitch.lean)

Appendix A. Weighted averages, count vectors and the lower estimate.

[`Margin.Channel.Panel.back_switch`](../lean/SheetSwitch.lean#L21) · [`Margin.Channel.Panel.switch_eq`](../lean/SheetSwitch.lean#L28) · [`Margin.Channel.Panel.switch_move`](../lean/SheetSwitch.lean#L38) · [`Margin.Channel.Panel.unchanged`](../lean/SheetSwitch.lean#L49) · [`Margin.Channel.Panel.locate`](../lean/SheetSwitch.lean#L58) · [`Margin.Channel.Panel.size_other`](../lean/SheetSwitch.lean#L76) · [`Margin.Channel.Panel.cancellable`](../lean/SheetSwitch.lean#L87) · [`Margin.Channel.Panel.estimate`](../lean/SheetSwitch.lean#L100) · [`Margin.Channel.Panel.expected`](../lean/SheetSwitch.lean#L121) · [`Margin.Channel.Panel.abundant`](../lean/SheetSwitch.lean#L143)

### [CoverWeights](../lean/CoverWeights.lean)

Appendix A. Weighted averages, count vectors and the lower estimate.

[`Margin.Channel.Panel.discount_pos`](../lean/CoverWeights.lean#L24) · [`Margin.Channel.Panel.bond_interval`](../lean/CoverWeights.lean#L28) · [`Margin.Channel.Panel.bond_cost`](../lean/CoverWeights.lean#L38) · [`Margin.Channel.Panel.toll`](../lean/CoverWeights.lean#L59) · [`Margin.Channel.Panel.hard_comparison`](../lean/CoverWeights.lean#L75) · [`Margin.Channel.Panel.extract`](../lean/CoverWeights.lean#L91) · [`Margin.Channel.Panel.get_pressure`](../lean/CoverWeights.lean#L114) · [`Margin.Channel.Panel.loss_zero`](../lean/CoverWeights.lean#L143) · [`Margin.Channel.Panel.scale`](../lean/CoverWeights.lean#L161) · [`Margin.Channel.Panel.from_large`](../lean/CoverWeights.lean#L172) · [`Margin.Channel.Panel.soft_lower`](../lean/CoverWeights.lean#L186) · [`Margin.Channel.Panel.continuousZ`](../lean/CoverWeights.lean#L208) · [`Margin.Channel.Panel.hard_lower`](../lean/CoverWeights.lean#L215)

### [PartitionCount](../lean/PartitionCount.lean)

Appendix A. Weighted averages, count vectors and the lower estimate.

[`Margin.Parts.total`](../lean/PartitionCount.lean#L23) · [`Margin.Parts.count_bound`](../lean/PartitionCount.lean#L27) · [`Margin.Parts.prod_count`](../lean/PartitionCount.lean#L30) · [`Margin.Parts.ways`](../lean/PartitionCount.lean#L51) · [`Margin.Parts.count_eq`](../lean/PartitionCount.lean#L65) · [`Margin.Parts.exists_word`](../lean/PartitionCount.lean#L73) · [`Margin.Parts.word_count`](../lean/PartitionCount.lean#L87) · [`Margin.Parts.marked`](../lean/PartitionCount.lean#L112) · [`Margin.Parts.block`](../lean/PartitionCount.lean#L120)

### [CentralType](../lean/CentralType.lean)

Appendix A. Weighted averages, count vectors and the lower estimate.

[`Margin.Channel.Frequencies.sum_one`](../lean/CentralType.lean#L20) · [`Margin.Channel.Frequencies.fact_pos`](../lean/CentralType.lean#L23) · [`Margin.Channel.Frequencies.mode`](../lean/CentralType.lean#L25) · [`Margin.Channel.Frequencies.portion_eq`](../lean/CentralType.lean#L54) · [`Margin.Channel.Frequencies.upper`](../lean/CentralType.lean#L65) · [`Margin.Channel.Frequencies.counts_sum`](../lean/CentralType.lean#L76) · [`Margin.Channel.Frequencies.best`](../lean/CentralType.lean#L80) · [`Margin.Channel.Frequencies.lower`](../lean/CentralType.lean#L97) · [`Margin.Channel.Frequencies.counted`](../lean/CentralType.lean#L117)

### [PortAverage](../lean/PortAverage.lean)

Appendix A. Weighted averages, count vectors and the lower estimate.

[`Margin.Channel.Panel.Law.marg`](../lean/PortAverage.lean#L42) · [`Margin.Channel.Panel.Law.marg0`](../lean/PortAverage.lean#L47) · [`Margin.Channel.Panel.Law.pay0`](../lean/PortAverage.lean#L54) · [`Margin.Channel.Panel.Law.pay_eq`](../lean/PortAverage.lean#L59) · [`Margin.Channel.Panel.Law.marg_pos`](../lean/PortAverage.lean#L68) · [`Margin.Channel.Panel.Law.matching`](../lean/PortAverage.lean#L76) · [`Margin.Channel.Panel.Law.cell0`](../lean/PortAverage.lean#L89) · [`Margin.Channel.Panel.Law.one_port`](../lean/PortAverage.lean#L92)

### [GroupedLower](../lean/GroupedLower.lean)

Appendix A. Weighted averages, count vectors and the lower estimate.

[`Margin.Channel.Panel.Law.decompose`](../lean/GroupedLower.lean#L18) · [`Margin.Channel.Panel.Law.sum_cover`](../lean/GroupedLower.lean#L31) · [`Margin.Channel.Panel.Law.nonnegative`](../lean/GroupedLower.lean#L45) · [`Margin.Channel.Panel.Law.mean_bound`](../lean/GroupedLower.lean#L51) · [`Margin.Channel.Panel.Law.supply`](../lean/GroupedLower.lean#L69) · [`Margin.Channel.Panel.Law.lower`](../lean/GroupedLower.lean#L81) · [`Margin.Channel.Panel.Law.one_state`](../lean/GroupedLower.lean#L86) · [`Margin.Channel.Panel.Law.expand`](../lean/GroupedLower.lean#L99)

### [QuotaRate](../lean/QuotaRate.lean)

Appendix A. Group sizes, attainable counts and calibration.

[`Margin.Quota.rate_pos`](../lean/QuotaRate.lean#L24) · [`Margin.Quota.factor_pos`](../lean/QuotaRate.lean#L26) · [`Margin.Quota.fact`](../lean/QuotaRate.lean#L31) · [`Margin.Quota.pair`](../lean/QuotaRate.lean#L38) · [`Margin.Quota.rate_cancel`](../lean/QuotaRate.lean#L45) · [`Margin.Quota.weight_mono`](../lean/QuotaRate.lean#L62) · [`Margin.Quota.weight_pred`](../lean/QuotaRate.lean#L66)

### [QuotaWords](../lean/QuotaWords.lean)

Appendix A. Group sizes, attainable counts and calibration.

[`Margin.Quota.content_total`](../lean/QuotaWords.lean#L25) · [`Margin.Quota.fiber`](../lean/QuotaWords.lean#L28) · [`Margin.Quota.multinomial`](../lean/QuotaWords.lean#L48) · [`Margin.Quota.start`](../lean/QuotaWords.lean#L63) · [`Margin.Quota.cost_condition`](../lean/QuotaWords.lean#L74) · [`Margin.Quota.alive`](../lean/QuotaWords.lean#L83)

### [QuotaTrim](../lean/QuotaTrim.lean)

Appendix A. Group sizes, attainable counts and calibration.

[`Margin.Quota.release_same`](../lean/QuotaTrim.lean#L21) · [`Margin.Quota.squeeze`](../lean/QuotaTrim.lean#L29) · [`Margin.Quota.smaller`](../lean/QuotaTrim.lean#L52) · [`Margin.Quota.trim`](../lean/QuotaTrim.lean#L64) · [`Margin.Quota.descend`](../lean/QuotaTrim.lean#L80) · [`Margin.Quota.rotated`](../lean/QuotaTrim.lean#L101) · [`Margin.Quota.weighted`](../lean/QuotaTrim.lean#L113)

### [LiveStates](../lean/LiveStates.lean)

Appendix A. Group sizes, attainable counts and calibration.

[`Margin.Sample.Setup.inhabited`](../lean/LiveStates.lean#L20) · [`Margin.Sample.Setup.ppos`](../lean/LiveStates.lean#L25) · [`Margin.Sample.Setup.on_live`](../lean/LiveStates.lean#L27) · [`Margin.Sample.Setup.normalized`](../lean/LiveStates.lean#L34) · [`Margin.Sample.Setup.raw_law`](../lean/LiveStates.lean#L37) · [`Margin.Sample.Setup.possible`](../lean/LiveStates.lean#L45) · [`Margin.Sample.Setup.combine`](../lean/LiveStates.lean#L52) · [`Margin.Sample.Setup.rational`](../lean/LiveStates.lean#L60) · [`Margin.Sample.Setup.open_all`](../lean/LiveStates.lean#L69)

### [CountRange](../lean/CountRange.lean)

Appendix A. Group sizes, attainable counts and calibration.

[`Margin.Calibration.row_add`](../lean/CountRange.lean#L27) · [`Margin.Calibration.col_add`](../lean/CountRange.lean#L33) · [`Margin.Calibration.row_le`](../lean/CountRange.lean#L40) · [`Margin.Calibration.col_le`](../lean/CountRange.lean#L46) · [`Margin.Calibration.balance`](../lean/CountRange.lean#L53) · [`Margin.Calibration.support`](../lean/CountRange.lean#L61) · [`Margin.Calibration.density_row`](../lean/CountRange.lean#L89) · [`Margin.Calibration.density_col`](../lean/CountRange.lean#L98)

### [AllMargins](../lean/AllMargins.lean)

Appendix A. Group sizes, attainable counts and calibration.

[`Margin.Calibration.initial`](../lean/AllMargins.lean#L24) · [`Margin.Calibration.opened`](../lean/AllMargins.lean#L41) · [`Margin.Calibration.convert`](../lean/AllMargins.lean#L59) · [`Margin.Calibration.lower`](../lean/AllMargins.lean#L72)

### [ApplyDouble](../lean/ApplyDouble.lean)

Section 10. Original target and unrestricted applications.

[`Margin.Cross.doubled_checked`](../lean/ApplyDouble.lean#L34)

### [CountProfiles](../lean/CountProfiles.lean)

Section 8. Count expansion, finite-degree bounds, lifts and variational limit.

[`Margin.Parts.hist_total`](../lean/CountProfiles.lean#L30) · [`Margin.Parts.aligned_margins`](../lean/CountProfiles.lean#L33) · [`Margin.Parts.plan_count`](../lean/CountProfiles.lean#L37) · [`Margin.Parts.box_iff`](../lean/CountProfiles.lean#L57) · [`Margin.Parts.pair_count`](../lean/CountProfiles.lean#L63) · [`Margin.Parts.group`](../lean/CountProfiles.lean#L78) · [`Margin.Parts.binomial`](../lean/CountProfiles.lean#L91) · [`Margin.Parts.factorization`](../lean/CountProfiles.lean#L99) · [`Margin.Parts.sum_profiles`](../lean/CountProfiles.lean#L113) · [`Margin.Parts.all_blocks`](../lean/CountProfiles.lean#L120) · [`Margin.Parts.ones`](../lean/CountProfiles.lean#L134) · [`Margin.Parts.plan_sum`](../lean/CountProfiles.lean#L138) · [`Margin.Parts.total_one`](../lean/CountProfiles.lean#L144)

### [BetheSample](../lean/BetheSample.lean)

Section 8. Count expansion, finite-degree bounds, lifts and variational limit.

[`Margin.Bethe.DS.le`](../lean/BetheSample.lean#L25) · [`Margin.Bethe.DS.flip`](../lean/BetheSample.lean#L28) · [`Margin.Bethe.raw_nn`](../lean/BetheSample.lean#L48) · [`Margin.Bethe.hist_le`](../lean/BetheSample.lean#L52) · [`Margin.Bethe.sub_pow`](../lean/BetheSample.lean#L55) · [`Margin.Bethe.row_form`](../lean/BetheSample.lean#L58) · [`Margin.Bethe.joint`](../lean/BetheSample.lean#L67) · [`Margin.Bethe.combo`](../lean/BetheSample.lean#L86) · [`Margin.Bethe.raw_stable`](../lean/BetheSample.lean#L98) · [`Margin.Bethe.amgm`](../lean/BetheSample.lean#L113) · [`Margin.Bethe.raw_good`](../lean/BetheSample.lean#L123)

### [BetheGroups](../lean/BetheGroups.lean)

Section 8. Count expansion, finite-degree bounds, lifts and variational limit.

[`Margin.Bethe.used_insert`](../lean/BetheGroups.lean#L36) · [`Margin.Bethe.join`](../lean/BetheGroups.lean#L41) · [`Margin.Bethe.bind_cell`](../lean/BetheGroups.lean#L49) · [`Margin.Bethe.bind_all`](../lean/BetheGroups.lean#L66) · [`Margin.Bethe.lower`](../lean/BetheGroups.lean#L82) · [`Margin.Bethe.certain`](../lean/BetheGroups.lean#L87) · [`Margin.Bethe.inactive`](../lean/BetheGroups.lean#L102) · [`Margin.Bethe.agree`](../lean/BetheGroups.lean#L112)

### [BetheLower](../lean/BetheLower.lean)

Section 8. Count expansion, finite-degree bounds, lifts and variational limit.

[`Margin.Bethe.ypos`](../lean/BetheLower.lean#L22) · [`Margin.Bethe.stretch_pos`](../lean/BetheLower.lean#L25) · [`Margin.Bethe.factor_eq`](../lean/BetheLower.lean#L31) · [`Margin.Bethe.inside`](../lean/BetheLower.lean#L42) · [`Margin.Bethe.cell`](../lean/BetheLower.lean#L59) · [`Margin.Bethe.scale_value`](../lean/BetheLower.lean#L74) · [`Margin.Bethe.both`](../lean/BetheLower.lean#L79) · [`Margin.Bethe.paid_product`](../lean/BetheLower.lean#L85) · [`Margin.Bethe.aligned_value`](../lean/BetheLower.lean#L94) · [`Margin.Bethe.val_nonneg`](../lean/BetheLower.lean#L103)

### [BinomialCentre](../lean/BinomialCentre.lean)

Section 8. Count expansion, finite-degree bounds, lifts and variational limit.

[`Margin.Bethe.adjacent`](../lean/BinomialCentre.lean#L20) · [`Margin.Bethe.mode`](../lean/BinomialCentre.lean#L34) · [`Margin.Bethe.centre`](../lean/BinomialCentre.lean#L55) · [`Margin.Bethe.plan_le_one`](../lean/BinomialCentre.lean#L65) · [`Margin.Bethe.main_term`](../lean/BinomialCentre.lean#L77) · [`Margin.Bethe.local_bound`](../lean/BinomialCentre.lean#L93) · [`Margin.Bethe.emp_DS`](../lean/BinomialCentre.lean#L105) · [`Margin.Bethe.emp_supported`](../lean/BinomialCentre.lean#L111) · [`Margin.Bethe.profile_bound`](../lean/BinomialCentre.lean#L116) · [`Margin.Bethe.size`](../lean/BinomialCentre.lean#L146)

### [BetheMaximum](../lean/BetheMaximum.lean)

Section 8. Count expansion, finite-degree bounds, lifts and variational limit.

[`Margin.Bethe.closed_all`](../lean/BetheMaximum.lean#L28) · [`Margin.Bethe.proj`](../lean/BetheMaximum.lean#L33) · [`Margin.Bethe.closed`](../lean/BetheMaximum.lean#L36) · [`Margin.Bethe.compact`](../lean/BetheMaximum.lean#L57) · [`Margin.Bethe.extend`](../lean/BetheMaximum.lean#L64) · [`Margin.Bethe.value_continuous`](../lean/BetheMaximum.lean#L78) · [`Margin.Bethe.empty`](../lean/BetheMaximum.lean#L96) · [`Margin.Bethe.finite_roots`](../lean/BetheMaximum.lean#L131) · [`Margin.Bethe.error_limit`](../lean/BetheMaximum.lean#L142)

### [LiftAverage](../lean/LiftAverage.lean)

Section 8. Count expansion, finite-degree bounds, lifts and variational limit.

[`Margin.Parts.hit_of_work`](../lean/LiftAverage.lean#L38) · [`Margin.Parts.replay`](../lean/LiftAverage.lean#L69) · [`Margin.Parts.reads`](../lean/LiftAverage.lean#L72) · [`Margin.Parts.fixed_lift`](../lean/LiftAverage.lean#L76) · [`Margin.Parts.uniform`](../lean/LiftAverage.lean#L101)

### [DegreeLifts](../lean/DegreeLifts.lean)

Section 8. Count expansion, finite-degree bounds, lifts and variational limit.

[`Margin.Bethe.degree_eq`](../lean/DegreeLifts.lean#L22) · [`Margin.Bethe.perm_congr`](../lean/DegreeLifts.lean#L39) · [`Margin.Bethe.unfold_one`](../lean/DegreeLifts.lean#L47) · [`Margin.Bethe.raised_nonneg`](../lean/DegreeLifts.lean#L66) · [`Margin.Bethe.raised_support`](../lean/DegreeLifts.lean#L73) · [`Margin.Bethe.raised_DS`](../lean/DegreeLifts.lean#L81) · [`Margin.Bethe.lifted_value`](../lean/DegreeLifts.lean#L93)

### [ExpectedLift](../lean/ExpectedLift.lean)

Section 10. Original target and unrestricted applications.

[`Margin.Cross.expectation`](../lean/ExpectedLift.lean#L17)

### [GridPrecision](../lean/GridPrecision.lean)

Sections 6–7. Grid inequality and Table 1.

[`Margin.LogBox.small`](../lean/GridPrecision.lean#L27) · [`Margin.LogBox.scales`](../lean/GridPrecision.lean#L32) · [`Margin.LogBox.refined`](../lean/GridPrecision.lean#L40) · [`Margin.LogBox.scaled_term`](../lean/GridPrecision.lean#L64) · [`Margin.LogBox.tuple_iff`](../lean/GridPrecision.lean#L99) · [`Margin.LogBox.gridChecked`](../lean/GridPrecision.lean#L125) · [`Margin.LogBox.gap_bounds`](../lean/GridPrecision.lean#L130) · [`Margin.LogBox.ordered_iff`](../lean/GridPrecision.lean#L172)

### [ScoreWitness](../lean/ScoreWitness.lean)

Section 7. Directed logarithm bounds, affine estimates and exceptional scores.

[`Margin.LogBox.le_blend`](../lean/ScoreWitness.lean#L33) · [`Margin.LogBox.le_base`](../lean/ScoreWitness.lean#L46) · [`Margin.LogBox.le_rate`](../lean/ScoreWitness.lean#L54) · [`Margin.LogBox.lower_score`](../lean/ScoreWitness.lean#L70) · [`Margin.LogBox.close_score`](../lean/ScoreWitness.lean#L86) · [`Margin.LogBox.examples`](../lean/ScoreWitness.lean#L106)

### [OrbitSizes](../lean/OrbitSizes.lean)

Section 7. Exceptional matrices, orbit counts and minima.

[`Margin.Orbit.shifts`](../lean/OrbitSizes.lean#L25) · [`Margin.Orbit.identity`](../lean/OrbitSizes.lean#L28) · [`Margin.Orbit.here`](../lean/OrbitSizes.lean#L30) · [`Margin.Orbit.back`](../lean/OrbitSizes.lean#L32) · [`Margin.Orbit.same_orbit`](../lean/OrbitSizes.lean#L35) · [`Margin.Orbit.multiplicity`](../lean/OrbitSizes.lean#L46) · [`Margin.Orbit.orbit_card`](../lean/OrbitSizes.lean#L56) · [`Margin.Orbit.swap_eq`](../lean/OrbitSizes.lean#L71) · [`Margin.Orbit.all_swaps`](../lean/OrbitSizes.lean#L76) · [`Margin.Orbit.sum_swaps`](../lean/OrbitSizes.lean#L81) · [`Margin.Orbit.invariant`](../lean/OrbitSizes.lean#L98) · [`Margin.Orbit.rot_score`](../lean/OrbitSizes.lean#L105) · [`Margin.Orbit.key_eq`](../lean/OrbitSizes.lean#L113) · [`Margin.Orbit.separated`](../lean/OrbitSizes.lean#L118) · [`Margin.Orbit.by_code`](../lean/OrbitSizes.lean#L135)

### [CanonicalTables](../lean/CanonicalTables.lean)

Section 7. Exceptional matrices, orbit counts and minima.

[`Margin.Orbit.no_repeats`](../lean/CanonicalTables.lean#L24) · [`Margin.Orbit.belongs`](../lean/CanonicalTables.lean#L33) · [`Margin.Orbit.family`](../lean/CanonicalTables.lean#L42) · [`Margin.Orbit.count_tables`](../lean/CanonicalTables.lean#L60) · [`Margin.Orbit.scale_census`](../lean/CanonicalTables.lean#L94)

### [TableCounts](../lean/TableCounts.lean)

Section 7. Exceptional matrices, orbit counts and minima.

[`Margin.Orbit.census2`](../lean/TableCounts.lean#L19) · [`Margin.Orbit.census3`](../lean/TableCounts.lean#L26) · [`Margin.Orbit.census4`](../lean/TableCounts.lean#L41) · [`Margin.Orbit.census5`](../lean/TableCounts.lean#L72) · [`Margin.Orbit.counts_of_product`](../lean/TableCounts.lean#L74)

### [TiltTranspose](../lean/TiltTranspose.lean)

Section 9. Row estimates, labelled layers, transposition and numerical forms.

[`Margin.Tilt.transpose_split`](../lean/TiltTranspose.lean#L22) · [`Margin.Tilt.transpose_total`](../lean/TiltTranspose.lean#L28) · [`Margin.Tilt.transpose_scaled`](../lean/TiltTranspose.lean#L38)
