# A coefficient inequality for finite-cover Bethe permanents

**Chen Yanxi** · Lean 4.35.0 · [Manuscript v1.3.0](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/dd7f869a41c2abd5e1e13c9cd7cca52204139235/output/pdf/ConstantMarginInequality.pdf) · [Full development](https://github.com/yxchen-leo/constant-margin-matrix-inequality/tree/dd7f869a41c2abd5e1e13c9cd7cca52204139235) · [Source credits](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/dd7f869a41c2abd5e1e13c9cd7cca52204139235/docs/contributions.md)

[Statement file](lean/Challenge.lean) · [Solutions](lean/Solution.lean) · [Comparator](lean/comparator.json) · [Metadata](formalization.yaml) · [Proof guide](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/dd7f869a41c2abd5e1e13c9cd7cca52204139235/docs/lean-bridge.md) · [Full theorem map](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/dd7f869a41c2abd5e1e13c9cd7cca52204139235/docs/theorem-map.md)

## What the comparison proves

Take a square matrix $B$ of nonnegative integers of order $k\ge 1$, with every row and column sum equal to $N$. Fix $0<M<N$ and put $C=\binom NM$. For each matrix $0\le A\le B$ of integers with common row and column sum $M$, multiply the ratios $\binom{b}{a}/\binom{N-b}{M-a}$ over corresponding cells $a=A_{ij}$ and $b=B_{ij}$. Let $S$ be the sum of the products and put $Z=S/C^{2k-k^2}$, with an integer exponent. The answer to [Navin K.'s question](https://mathoverflow.net/questions/198423) is $Z\ge1$. Item 100 verifies [the original rational statement by @caprest](https://github.com/lefttosolve2/open-math-agents/blob/7a565c6b4cad04e0ae5bdeca9ca0a252ec228be6/statements/mo-198423.lean). It imposes no upper bound on the order.

Equality holds precisely when $B$ is $N$ times a permutation matrix. Otherwise $Z^2\ge1+2/C^{2k}$. The proof switches a single entry between two copies of $B$. A pair of splits survives exactly when the corresponding entries agree. At a mixed entry one can realize at least two counts. Just two missing ordered pairs already give the loss in (10.2).

The unnormalized switch identity assumes only $M\le N$. Natural subtraction in Lean truncates at zero, and division by zero in the rationals gives zero. With the required margins, $M-a\le N-b$ for every admissible split, so the denominators are positive by `Margin.positiveDenom`. The switch preserves these margins by `Margin.Cross.lift_margins`. The size-one case and the zero entries of $B$ therefore use the same normalization as the other cases.

The non-strict comparison in every order follows the [earlier proof by yukiiqwq245](https://github.com/yukiiqwq245/Math/blob/da72eb5945121186f9d72424a25da563e4517c8f/Conjecture28/HKV28/Conjecture28.lean#L17-L20). [AllMargins](lean/AllMargins.lean) implements its mathematical argument in this project. [ApplyDouble](lean/ApplyDouble.lean) applies it in order $2k$ to complete the proof of the gap. The statements at positions 40–42 require no hypothesis about comparison in doubled order.

## Separate proofs and their scope

**Real stability.** [Independent](lean/Independent.lean) proves Theorem 1.1 for all positive splits in orders one through four. For $k\ge4$ the proof also works with a real bound $3\le D\le k$ on the number of positive entries of each row and

$
\min(M,N-M)\ge\max\left\{3,\frac k2,
\frac{k^2}{\pi(k-1)}\left(\frac{D}{D-1}\right)^{(k-1)(D-1)^2/D}\right\}.
$

The numerical form uses the row support of the matrix being evaluated. The uniform cutoff uses $D=k$. The order-four argument verifies the affine bounds and the six exceptional cases, including the exact values in the two tables. The kernel checks the finite inequalities and the completeness of the enumeration from Lean data.

**One unrestricted row or column.** Theorem 9.3 proves the comparison and its equality criterion at every order and every positive split when all but at most one row have at most two positive entries, or when the corresponding column condition holds. The proof uses the complementary product bound of Lemma 9.1.

**Dilation.** Item 79 is an implication from a comparison of the entire sum at each successive doubling of both margins. Item 92 rules out the stronger argument comparing individual groups of terms. The example leaves the sign of the full difference undecided. Neither the gap theorem nor the rational target uses the hypothesis of item 79.

## Lift interpretation and the limit

For a nonnegative real square matrix $X$, replace each entry by its product with an independent uniform permutation matrix of order $n$. Write $P_n(X)$ for the expected permanent. The coefficient of the monomial with exponent matrix $B$ in $P_M P_{N-M}$ divided by its coefficient in $P_N$ is $Z$. The comparison gives $P_N(X)\le P_M(X)P_{N-M}(X)$. Equality is equivalent to the support of $X$ having at most one perfect matching. The product form includes the zero case.

For the variational Bethe permanent $b$ and positive $n$, every individual lift has permanent at least $b^n$ and $P_n(X)\le(n+1)^{2k^2} b^n$. [DegreeLifts](lean/DegreeLifts.lean) identifies the ordinary limit of the $n$th roots with $b$ and with the infimum of every positive tail, directly from the finite-degree bounds. When there is no supported perfect matching the variational feasible set is empty and $b=0$.

## Compared statements

[Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000085&version=1) compared five statements. This v2 candidate includes all 100 statements in the [release configuration](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/dd7f869a41c2abd5e1e13c9cd7cca52204139235/lean/comparator.json). It retains positions 1–39 from the [42-statement candidate](https://github.com/yxchen-leo/constant-margin-matrix-inequality/tree/6a58768fbc252ddffb586aa6577546fbf7d10d24), strengthens 40–42 and adds 58 statements. The three earlier conditional theorems remain in the [supporting audit](lean/audit.json). Each link below gives the exact hypotheses and the corresponding Lean proof.

| No. | Statement | Mathematical content | Proof |
| ---: | --- | --- | --- |
| 1 | [`MatchingSlot.contract`](lean/Challenge.lean#L116-L120) | Lemma 2.2. The capacity estimate from a scalar lower bound and AD ≤ BC, including zeros. | [MatchingSlot](lean/MatchingSlot.lean#L69) |
| 2 | [`ForestCharge.component`](lean/Challenge.lean#L127-L130) | Lemma 4.1. Sum of 2x − x² on one component given size and mass bounds. | [ForestCharge](lean/ForestCharge.lean#L40) |
| 3 | [`ForestCharge.residual`](lean/Challenge.lean#L132-L136) | Equation (4.1) from the prefix bounds for decreasing weights with nonnegative final value. | [ForestCharge](lean/ForestCharge.lean#L85) |
| 4 | [`ForestCharge.four_rows`](lean/Challenge.lean#L138-L140) | Equation (6.1) by summing the four omitted-row bounds. | [ForestCharge](lean/ForestCharge.lean#L96) |
| 5 | [`ForestCharge.curvature`](lean/Challenge.lean#L142-L143) | Section 6. Positivity of the final lower bound on the second derivative for r ≤ m, t > 0 and l ≤ 7/10. | [ForestCharge](lean/ForestCharge.lean#L104) |
| 6 | [`CoverMass.profile`](lean/Challenge.lean#L151-L156) | Equation (1.4) for one summand on a finite index type under the complementary bounds. | [CoverMass](lean/CoverMass.lean#L48) |
| 7 | [`TailLimit.log_limit`](lean/Challenge.lean#L163-L167) | Corollary 1.2. Limit of log P(n) divided by n, given the exponential lower bound and the product comparison on a tail. | [TailLimit](lean/TailLimit.lean#L70) |
| 8 | [`Margin.positiveDenom`](lean/Challenge.lean#L178-L180) | Equation (1.1). Every denominator in an admissible summand is positive. | [MatrixBridge](lean/MatrixBridge.lean#L37) |
| 9 | [`Margin.symmetric`](lean/Challenge.lean#L182-L183) | Complementation preserves the unnormalized sum in (1.1). | [MatrixBridge](lean/MatrixBridge.lean#L221) |
| 10 | [`Margin.profileSum`](lean/Challenge.lean#L185-L187) | Equation (1.4). The normalized rational sum equals convolution divided by the coefficient. | [MatrixBridge](lean/MatrixBridge.lean#L58) |
| 11 | [`Margin.comparison`](lean/Challenge.lean#L189-L191) | Equivalence of the unnormalized problem and comparison of the coefficients, using integer exponents. | [MatrixBridge](lean/MatrixBridge.lean#L65) |
| 12 | [`Margin.unique_matrix`](lean/Challenge.lean#L193-L194) | Each admissible matrix has exactly one bounded encoding. | [MatrixBridge](lean/MatrixBridge.lean#L73) |
| 13 | [`Margin.expansion`](lean/Challenge.lean#L196-L199) | Equation (1.4). Product of the two finite evaluations as a sum with convolution coefficients. | [MatrixBridge](lean/MatrixBridge.lean#L161) |
| 14 | [`Margin.pointwise`](lean/Challenge.lean#L201-L204) | Section 8. Product inequality at a nonnegative matrix from the rational bounds on its support. | [MatrixBridge](lean/MatrixBridge.lean#L184) |
| 15 | [`Margin.perm_equality`](lean/Challenge.lean#L206-L207) | Theorem 1.1. Equality for every scaled permutation in any order. | [SmallOrders](lean/SmallOrders.lean#L42) |
| 16 | [`Margin.totalTwo`](lean/Challenge.lean#L209-L210) | Section 5. Exact order-two sum of one plus the minimum of M, N−M, b and N−b. | [SmallOrders](lean/SmallOrders.lean#L122) |
| 17 | [`Margin.orderTwo`](lean/Challenge.lean#L212-L213) | Section 5. Order-two bound with equality exactly at b = 0 or b = N. | [SmallOrders](lean/SmallOrders.lean#L133) |
| 18 | [`Margin.smallOrders`](lean/Challenge.lean#L215-L219) | Theorem 1.1(1). Rational catalogue inequality with the additional restriction k ≤ 2. | [SmallOrders](lean/SmallOrders.lean#L143) |
| 19 | [`Margin.numericalSmall`](lean/Challenge.lean#L221-L223) | Corollary 8.1. Numerical product inequality in orders one and two. | [SmallOrders](lean/SmallOrders.lean#L155) |
| 20 | [`Margin.decompose`](lean/Challenge.lean#L225-L227) | Section 7. Decomposition of an integer matrix of common margin n into n supported permutation matrices. | [Support](lean/Support.lean#L49) |
| 21 | [`Margin.zero_eval`](lean/Challenge.lean#L229-L229) | Section 8. All positive degrees vanish in the absence of a supported perfect matching. | [Support](lean/Support.lean#L88) |
| 22 | [`Margin.evaluated_sharp`](lean/Challenge.lean#L231-L235) | Corollary 8.1. Product comparison and its equality criterion from the sharp coefficient hypotheses on the support. | [Support](lean/Support.lean#L132) |
| 23 | [`Margin.sharpSmall`](lean/Challenge.lean#L237-L238) | Theorem 1.1(1). Sharp coefficient statement on the support for k = 1 or 2. | [Support](lean/Support.lean#L180) |
| 24 | [`Margin.evaluated_small`](lean/Challenge.lean#L240-L244) | Corollary 8.1 with the equality criterion unconditionally for k = 1 or 2 and nonnegative matrices. | [Support](lean/Support.lean#L188) |
| 25 | [`Margin.scaled_coeff`](lean/Challenge.lean#L246-L246) | Section 8. Every scaled permutation has coefficient one. | [Support](lean/Support.lean#L204) |
| 26 | [`Margin.matching_bound`](lean/Challenge.lean#L248-L249) | Section 8. Exponential lower bound from any one permutation in a nonnegative matrix. | [Support](lean/Support.lean#L215) |
| 27 | [`Margin.positive_iff`](lean/Challenge.lean#L251-L252) | At any positive margin the evaluation at a nonnegative matrix is positive exactly when there is a supported perfect matching. | [Support](lean/Support.lean#L224) |
| 28 | [`Margin.from_coefficients`](lean/Challenge.lean#L256-L259) | Corollary 1.2. Convergence to the infimum from index L given all supported comparisons with both indices at least L. | [CoverLimit](lean/CoverLimit.lean#L64) |
| 29 | [`Margin.limit_small`](lean/Challenge.lean#L261-L262) | Corollary 1.2. Convergence to the infimum of any positive tail for nonnegative matrices in orders one and two. | [CoverLimit](lean/CoverLimit.lean#L75) |
| 30 | [`Margin.from_limsup`](lean/Challenge.lean#L264-L269) | Corollary 1.2. Convergence and every tail infimum from a global lower bound, eventual upper boundedness and a limsup equal to that lower bound. | [CoverLimit](lean/CoverLimit.lean#L81) |
| 31 | [`Margin.Tilt.product_ceiling`](lean/Challenge.lean#L330-L334) | Lemma 9.1. Sharp product bound for unrestricted group counts and a one-sided cap. | [TiltProduct](lean/TiltProduct.lean#L41) |
| 32 | [`Margin.Tilt.complement_product`](lean/Challenge.lean#L342-L346) | Proposition 9.2. Sharp row-complement inequality, extending yuka30240, note 2762309. | [TiltComplement](lean/TiltComplement.lean#L32) |
| 33 | [`Margin.Tilt.one_exception`](lean/Challenge.lean#L353-L356) | Theorem 9.3. Original rational inequality and equality criterion with one arbitrary row. | [TiltOne](lean/TiltOne.lean#L67) |
| 34 | [`Margin.Tilt.one_column`](lean/Challenge.lean#L358-L361) | Theorem 9.3. The independent comparison and equality cases with one unrestricted column. | [TiltTranspose](lean/TiltTranspose.lean#L43) |
| 35 | [`Margin.Tilt.numerical`](lean/Challenge.lean#L366-L370) | Section 9. Unconditional evaluation inequality and equality cases for one exceptional row. | [TiltNumerical](lean/TiltNumerical.lean#L37) |
| 36 | [`Margin.Tilt.limit`](lean/Challenge.lean#L372-L373) | Section 9 and Corollary 1.2. Convergence of the rooted evaluations to the tail infimum on the same supports. | [TiltNumerical](lean/TiltNumerical.lean#L45) |
| 37 | [`Margin.Cross.cell_values`](lean/Challenge.lean#L384-L386) | Lemma 10.1. Exact range of the split at a single prescribed entry. | [CrossRange](lean/CrossRange.lean#L52) |
| 38 | [`Margin.Cross.loss_exact`](lean/Challenge.lean#L388-L390) | Equation (10.1). All mass lost by the switch comes from disagreeing pairs. | [CrossLoss](lean/CrossLoss.lean#L30) |
| 39 | [`Margin.Cross.normalized_gap`](lean/Challenge.lean#L392-L394) | Equation (10.2). Quantified loss under a switch at any mixed entry. | [CrossDouble](lean/CrossDouble.lean#L45) |
| 40 | [`Margin.Cross.gap_all_orders`](lean/Challenge.lean#L396-L399) | Theorem 1.3. Strictness and the explicit squared gap at every nonpermutation table. | [ApplyDouble](lean/ApplyDouble.lean#L37) |
| 41 | [`Margin.Cross.rational_all_orders`](lean/Challenge.lean#L401-L403) | Theorem 1.3. All-order rational lower bound and equality exactly at scaled permutations. | [ApplyDouble](lean/ApplyDouble.lean#L43) |
| 42 | [`Margin.Cross.evaluations_all_orders`](lean/Challenge.lean#L405-L409) | Section 10 and Corollary 8.1. For nonnegative matrices, equality holds precisely for at most one supported permutation. | [ApplyDouble](lean/ApplyDouble.lean#L63) |
| 43 | [`MatchingSlot.binary_pair`](lean/Challenge.lean#L453-L461) | Lemma 2.2. The stable binary contraction preserves stability and a positive lower bound for capacity. | [StableSlots](lean/StableSlots.lean#L139) |
| 44 | [`ForestSample.capacity`](lean/Challenge.lean#L474-L477) | Section 2. A probability generating polynomial has capacity one at its vector of means. | [Attachment](lean/Attachment.lean#L84) |
| 45 | [`LargeMargin.row_charge`](lean/Challenge.lean#L492-L495) | Section 4. The tangent bound summed over a row with support bounded by a real number D ≥ 2. | [LargeMargin](lean/LargeMargin.lean#L56) |
| 46 | [`Margin.Rem.R_pos`](lean/Challenge.lean#L504-L504) | Lemma 3.4. The Stirling remainder is positive on the positive half-line. | [StirlingScale](lean/StirlingScale.lean#L96) |
| 47 | [`Margin.Rem.R_lt`](lean/Challenge.lean#L506-L506) | Lemma 3.4. The Stirling remainder decreases strictly. | [StirlingScale](lean/StirlingScale.lean#L87) |
| 48 | [`Margin.Rem.scale`](lean/Challenge.lean#L508-L509) | Lemma 3.4. The difference of the remainders at x and cx is nondecreasing for 0 < c ≤ 1. | [StirlingScale](lean/StirlingScale.lean#L100) |
| 49 | [`Margin.Sparse.choose`](lean/Challenge.lean#L538-L540) | Lemma 4.1. Select a forest satisfying the residual estimate for arbitrary real weights under the fractional inequalities. | [FractionalForest](lean/FractionalForest.lean#L89) |
| 50 | [`Margin.Atom.peak`](lean/Challenge.lean#L547-L548) | Lemma 4.2. At positive counts the hypergeometric mass is at most 25/46 in the stated range. | [AdjacentPeak](lean/AdjacentPeak.lean#L145) |
| 51 | [`OrderFour.grid`](lean/Challenge.lean#L560-L562) | Equation (6.3). The strict grid inequality holds for every nonpure ordered row in the small-margin range. | [Grid](lean/Grid.lean#L143) |
| 52 | [`OrderFour.indivisible`](lean/Challenge.lean#L568-L571) | Section 7. Given both score bounds, a single indivisible entry forces a negative sum of four scores. | [ExceptionRows](lean/ExceptionRows.lean#L47) |
| 53 | [`Margin.Board.g_lt`](lean/Challenge.lean#L601-L602) | Lemma 3.5. The logarithmic upper bound for the binomial mass at the mean. | [ContinuousMass](lean/ContinuousMass.lean#L54) |
| 54 | [`Margin.Board.cost_lt`](lean/Challenge.lean#L604-L605) | Lemma 3.5. The strict upper bound on the cost of any proper nonempty group. | [ContinuousMass](lean/ContinuousMass.lean#L89) |
| 55 | [`Margin.Board.S_large`](lean/Challenge.lean#L613-L614) | Section 6. Every nonpure row has negative score for 1 ≤ m ≤ 11 and N ≥ 8m. | [RowScore](lean/RowScore.lean#L32) |
| 56 | [`Margin.Board.estimate`](lean/Challenge.lean#L623-L625) | Sections 3 and 6. Positivity of Z and the bound on −log Z for any reserved row. | [SelectForest](lean/SelectForest.lean#L81) |
| 57 | [`Margin.Board.average`](lean/Challenge.lean#L627-L628) | Equation (6.1). The average over the four choices of reserved row. | [SelectForest](lean/SelectForest.lean#L101) |
| 58 | [`Margin.Board.strict_S`](lean/Challenge.lean#L630-L631) | Section 6. Negative total row score gives strict inequality in order four. | [SelectForest](lean/SelectForest.lean#L113) |
| 59 | [`Margin.Board.large`](lean/Challenge.lean#L633-L636) | Theorem 1.1(2). Strictness at nonscaled tables above the threshold for the smaller margin. | [HighRange](lean/HighRange.lean#L19) |
| 60 | [`Margin.Board.threshold_examples`](lean/Challenge.lean#L638-L644) | Section 1. The six strict lower and upper bounds giving the example cutoffs for orders four to six. | [HighRange](lean/HighRange.lean#L60) |
| 61 | [`Margin.Board.four`](lean/Challenge.lean#L646-L647) | Theorem 1.1(1). Order-four strictness after reflection to the smaller margin. | [HighRange](lean/HighRange.lean#L87) |
| 62 | [`Margin.LogBox.tight_grid`](lean/Challenge.lean#L675-L678) | Table 1. The count and the exact rounding down of the minimum gap in thousandths at each margin. | [GridPrecision](lean/GridPrecision.lean#L144) |
| 63 | [`Margin.LogBox.grid_count`](lean/Challenge.lean#L680-L680) | Table 1. The number of sorted nonpure rows on the ten grids totals 109. | [GridPrecision](lean/GridPrecision.lean#L176) |
| 64 | [`Margin.LogBox.reduce`](lean/Challenge.lean#L682-L684) | Section 7. For 1 ≤ m ≤ 11 after reflection, a nonpure row implies negative total score or a fully divisible exception. | [FiniteWeights](lean/FiniteWeights.lean#L237) |
| 65 | [`Margin.LogBox.rounded_scores`](lean/Challenge.lean#L686-L692) | Table 2. Both score bounds hold with witnesses to sharp rounding upwards in millionths. | [ScoreWitness](lean/ScoreWitness.lean#L125) |
| 66 | [`Margin.Orbit.table_counts`](lean/Challenge.lean#L714-L716) | Table 2. Exact labelled and orbit counts for all six divisible families. | [TableCounts](lean/TableCounts.lean#L78) |
| 67 | [`Margin.Orbit.strict_minima`](lean/Challenge.lean#L721-L727) | Table 2. The six strict minima as least elements of the rational value sets. | [OrderFourCases](lean/OrderFourCases.lean#L58) |
| 68 | [`Margin.Three.three`](lean/Challenge.lean#L734-L735) | Theorem 1.1(1). Order-three strictness after reflection to the smaller margin. | [OrderThree](lean/OrderThree.lean#L98) |
| 69 | [`Margin.Independent.normalized`](lean/Challenge.lean#L751-L753) | Theorem 1.1. The independent bound for Z with equality precisely at scaled permutations in both ranges. | [Independent](lean/Independent.lean#L49) |
| 70 | [`Margin.Independent.rational`](lean/Challenge.lean#L755-L758) | Theorem 1.1. Original signed rational lower bound and equality criterion in both ranges. | [Independent](lean/Independent.lean#L60) |
| 71 | [`Margin.Independent.coefficient`](lean/Challenge.lean#L760-L763) | Theorem 1.1 and (1.4). Sharp comparison of factorial coefficients in both ranges. | [Independent](lean/Independent.lean#L69) |
| 72 | [`Margin.Independent.supported`](lean/Challenge.lean#L765-L766) | Corollary 8.1. The sharp comparison applies on every contributing exponent table. | [Independent](lean/Independent.lean#L87) |
| 73 | [`Margin.Independent.numerical`](lean/Challenge.lean#L768-L772) | Corollary 8.1. Numerical product inequality with equality exactly for at most one supported permutation. | [Independent](lean/Independent.lean#L96) |
| 74 | [`Margin.Independent.degrees`](lean/Challenge.lean#L774-L778) | Corollary 8.1. The same sharp product inequality for powers of the rooted evaluations. | [Independent](lean/Independent.lean#L110) |
| 75 | [`Margin.Independent.tail`](lean/Challenge.lean#L780-L782) | Section 8. Convergence to the infimum of any positive tail starting in the independent range. | [Independent](lean/Independent.lean#L118) |
| 76 | [`Margin.Independent.onset`](lean/Challenge.lean#L784-L785) | Section 8. For each order there is an onset valid for every support. | [Independent](lean/Independent.lean#L126) |
| 77 | [`Margin.Independent.eventually_sharp`](lean/Challenge.lean#L787-L789) | Section 8. Eventual sharp comparisons and convergence to the infimum of the corresponding tail. | [Independent](lean/Independent.lean#L135) |
| 78 | [`Margin.Independent.eventual`](lean/Challenge.lean#L793-L794) | Section 8. The normalized inequality holds under all sufficiently large integral dilations. | [Dilations](lean/Dilations.lean#L25) |
| 79 | [`Margin.Independent.from_doubling`](lean/Challenge.lean#L796-L800) | Section 8. Conditional implication from the full-sum doubling comparison at every dyadic step. | [Dilations](lean/Dilations.lean#L37) |
| 80 | [`Margin.Parts.average`](lean/Challenge.lean#L818-L818) | Section 8. Exact expectation of the permanent of a uniform permutation lift, including all factorial factors. | [LiftAverage](lean/LiftAverage.lean#L124) |
| 81 | [`Margin.Bethe.finite_lower`](lean/Challenge.lean#L837-L838) | Proposition 8.2. The nth power of every feasible Bethe objective bounds the finite evaluation below. | [BetheLower](lean/BetheLower.lean#L112) |
| 82 | [`Margin.Bethe.finite_upper`](lean/Challenge.lean#L840-L842) | Proposition 8.2. The polynomial-factor upper bound given a nonnegative upper bound for every feasible objective. | [BinomialCentre](lean/BinomialCentre.lean#L151) |
| 83 | [`Margin.Bethe.maximizer`](lean/Challenge.lean#L850-L851) | Equation (1.5). The variational value is attained whenever the feasible set is nonempty. | [BetheMaximum](lean/BetheMaximum.lean#L88) |
| 84 | [`Margin.Bethe.bounds`](lean/Challenge.lean#L853-L855) | Proposition 8.2 and (8.1). The two finite-degree bounds hold simultaneously for the ordinary Bethe permanent. | [BetheMaximum](lean/BetheMaximum.lean#L99) |
| 85 | [`Margin.Bethe.no_matching`](lean/Challenge.lean#L857-L858) | Section 8. Without a supported matching the feasible set is empty and the variational value is zero. | [BetheMaximum](lean/BetheMaximum.lean#L115) |
| 86 | [`Margin.Bethe.variational_limit`](lean/Challenge.lean#L860-L862) | Corollary 1.2. The rooted evaluations converge to the ordinary Bethe permanent and every positive tail has this infimum. | [BetheMaximum](lean/BetheMaximum.lean#L152) |
| 87 | [`Margin.Bethe.limsup_eq`](lean/Challenge.lean#L864-L865) | Equation (8.2). The limsup of the rooted evaluations is the ordinary Bethe permanent. | [BetheMaximum](lean/BetheMaximum.lean#L163) |
| 88 | [`Margin.Bethe.gurvits`](lean/Challenge.lean#L869-L870) | Section 8. The permanent dominates each feasible Bethe value in degree one. | [DegreeLifts](lean/DegreeLifts.lean#L56) |
| 89 | [`Margin.Bethe.every_lift`](lean/Challenge.lean#L872-L873) | Section 8. Every individual permutation lift satisfies the lower bound by the corresponding power of the Bethe permanent. | [DegreeLifts](lean/DegreeLifts.lean#L108) |
| 90 | [`Margin.Bethe.product`](lean/Challenge.lean#L875-L879) | Corollary 8.1. The actual finite-cover degrees satisfy the product comparison and equality criterion in the independent range. | [DegreeLifts](lean/DegreeLifts.lean#L25) |
| 91 | [`Margin.Bethe.lift_limit`](lean/Challenge.lean#L881-L883) | Corollary 1.2. Exact variational limit and every positive-tail infimum for the roots of the expected permanents. | [DegreeLifts](lean/DegreeLifts.lean#L33) |
| 92 | [`Margin.Cycle.obstruction`](lean/Challenge.lean#L912-L915) | Section 8. The cyclic example of order twelve has two ordered decompositions and grouped ratio 2(49/52)¹² below one. | [DoubledCycle](lean/DoubledCycle.lean#L154) |
| 93 | [`Margin.Cross.weak_all_orders`](lean/Challenge.lean#L921-L922) | Appendix A. The weak rational inequality in every order, following the earlier argument of yukiiqwq245. | [ApplyDouble](lean/ApplyDouble.lean#L22) |
| 94 | [`Margin.Cross.quantitative_all_orders`](lean/Challenge.lean#L924-L927) | Theorem 1.3. Explicit squared gap in the original rational quantities at every nonscaled table. | [ApplyDouble](lean/ApplyDouble.lean#L49) |
| 95 | [`Margin.Cross.coefficients_all_orders`](lean/Challenge.lean#L929-L932) | Theorem 1.3 and (1.4). Unrestricted coefficient comparison and exact equality criterion. | [ApplyDouble](lean/ApplyDouble.lean#L57) |
| 96 | [`Margin.Cross.root_limit_all_orders`](lean/Challenge.lean#L934-L936) | Section 10. The all-order comparison also gives convergence to the infimum of each positive tail. | [ApplyDouble](lean/ApplyDouble.lean#L73) |
| 97 | [`Margin.Cross.expectation_equality`](lean/Challenge.lean#L938-L942) | Section 10. Unrestricted product and equality for actual expected permanents. | [ExpectedLift](lean/ExpectedLift.lean#L20) |
| 98 | [`Margin.Cross.degree_product`](lean/Challenge.lean#L944-L948) | Section 10. Unrestricted product and equality for powers of the finite-cover Bethe permanents. | [ExpectedLift](lean/ExpectedLift.lean#L28) |
| 99 | [`Margin.Cross.permutation_lift_limit`](lean/Challenge.lean#L950-L953) | Section 10. The roots of the expected permanents converge to each positive-tail infimum via the all-order comparison. | [ExpectedLift](lean/ExpectedLift.lean#L37) |
| 100 | [`verified_MO198423`](lean/Challenge.lean#L979-L979) | MathOverflow 198423. Original rational target as formalized by @caprest, for every positive order and all interior margins. | [ApplyDouble](lean/ApplyDouble.lean#L82) |

## Verification

All 130 Lean sources and dependency pins match the full release. The [challenge](lean/Challenge.lean) uses only Mathlib imports. Its 100 intentional placeholders are outside the solution graph. The solution also contains 1,062 audited supporting theorems. Across the proof graph the only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. There are no proof placeholders in the solution.

With elan and the necessary Linux sandbox support for the last command, run

~~~sh
cd lean
lake exe cache get
lake build Solution Challenge Audit
lake comparator --config comparator.json
~~~

The [reproduction guide](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/dd7f869a41c2abd5e1e13c9cd7cca52204139235/docs/reproduction.md) explains how to check all 1,162 declarations, compile the two sides separately, compare the exported types and replay the solution dependencies in an empty kernel. The [workflow](.github/workflows/palomar.yml) requests full mechanical preflight.

## Sources, authorship and rights

The [discussion of MO 198423](https://lefttosolve.com/p/mo-198423/) includes the hypergeometric normalization by `mariebks` in [note 2653743](https://lefttosolve.com/api/desk/board?problem=mo-198423&since=2653742), the one-edge sum of squares in [note 2512019](https://lefttosolve.com/api/desk/board?problem=mo-198423&since=2512018) and conservation under a vertex switch in [note 2512496](https://lefttosolve.com/api/desk/board?problem=mo-198423&since=2512495). The binary contraction in [note 2502968](https://lefttosolve.com/api/desk/board?problem=mo-198423&since=2502967) and the non-strict bound on row complements in [note 2762309](https://lefttosolve.com/api/desk/board?problem=mo-198423&since=2762308) are due to `yuka30240`. Lemma 9.1 removes a separate cap on the second coordinate and characterizes equality. [Metadata](formalization.yaml) identifies further sources, related formalizations and the scope of the adaptations.

Chen Yanxi is the author and maintainer. OpenAI Codex (`gpt-6.3-astra`) assisted extensively with the proofs, computations, verification and exposition. The proofs have undergone automated and agent review. No independent human review of all the proofs is asserted. Priority and novelty are unknown.

The software is distributed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) and the [upstream notice](lean/UPSTREAM-NOTICE.txt). The linked manuscript retains its separate copyright.
