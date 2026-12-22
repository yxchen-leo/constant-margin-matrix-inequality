# Theorem map

[Manuscript](../output/pdf/ConstantMarginInequality.pdf) · [Lean project](../lean/README.md) · [Machine-readable map](../formalization.yaml)

In Lean 4.35.0 the proof covers a sharp product inequality, the full equality criterion with one unrestricted row or column and all other rows or columns of support size at most two, and an exact loss identity and quantitative lower bound for switching a mixed cell in any order. The resulting general gap theorem in this project takes the weak comparison in doubled order as input. The project also checks the normalization, orders one and two, the transfer to numerical matrices, convergence under explicit hypotheses and several scalar estimates.

The [second build](lean-bridge.md) uses Lean 4.33.1 to check Theorem 1.3 unconditionally. It imports the earlier result to supply the doubled-order comparison. It also proves the equality criterion and tail limit for expected permutation-lift permanents. Its 11 axiom checks are outside the counts below.

## Independently stated results

[Challenge.lean](../lean/Challenge.lean) imports only Mathlib. [Solution.lean](../lean/Solution.lean) imports the proofs in a separate environment. The [configuration](../lean/comparator.json) compares 42 statements and their referenced definitions.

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
| Lemma 9.1. Sharp product bound for unrestricted group counts and a one-sided cap. | [TiltProduct](../lean/TiltProduct.lean) | `Margin.Tilt.product_ceiling` |
| Proposition 9.2. Sharp row-complement inequality, extending yuka30240, note 2762309. | [TiltComplement](../lean/TiltComplement.lean) | `Margin.Tilt.complement_product` |
| Theorem 9.3. Original rational inequality and equality criterion with one arbitrary row. | [TiltOne](../lean/TiltOne.lean) | `Margin.Tilt.one_exception` |
| Theorem 9.3. The independent comparison and equality cases with one unrestricted column. | [TiltTranspose](../lean/TiltTranspose.lean) | `Margin.Tilt.one_column` |
| Section 9. Unconditional evaluation inequality and equality cases for one exceptional row. | [TiltNumerical](../lean/TiltNumerical.lean) | `Margin.Tilt.numerical` |
| Section 9 and Corollary 1.2. Convergence of the rooted evaluations to the tail infimum on the same supports. | [TiltNumerical](../lean/TiltNumerical.lean) | `Margin.Tilt.limit` |
| Lemma 10.1. Exact range of the split at a single prescribed entry. | [CrossRange](../lean/CrossRange.lean) | `Margin.Cross.cell_values` |
| Equation (10.1). All mass lost by the switch comes from disagreeing pairs. | [CrossLoss](../lean/CrossLoss.lean) | `Margin.Cross.loss_exact` |
| Equation (10.2). Quantified loss under a switch at any mixed entry. | [CrossDouble](../lean/CrossDouble.lean) | `Margin.Cross.normalized_gap` |
| Theorem 1.3. A doubled-order input implies a uniform positive gap in the squared ratio. | [CrossEquality](../lean/CrossEquality.lean) | `Margin.Cross.gap_of_double` |
| Theorem 1.3. All equality cases assuming the weak inequality in doubled order. | [CrossEquality](../lean/CrossEquality.lean) | `Margin.Cross.equality_of_double` |
| Section 10 and Corollary 8.1. Evaluation equality cases from the doubled-order bound, including zero support. | [CrossEquality](../lean/CrossEquality.lean) | `Margin.Cross.evaluation_of_double` |

## Further declarations

The [audit](../lean/audit.json) checks the axioms and replays the dependencies of 143 further declarations. They have no independent comparison target.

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
| Section 10. Projection of a stitched pair recovers its two splits. | [CrossBoundary](../lean/CrossBoundary.lean) | `Margin.Cross.proj_stitch` |
| Section 10. Every admissible split on the cover is reconstructed by stitching. | [CrossBoundary](../lean/CrossBoundary.lean) | `Margin.Cross.stitch_proj` |
| Section 10. The outgoing sum at one row of a stitched pair. | [CrossBoundary](../lean/CrossBoundary.lean) | `Margin.Cross.stitch_rows` |
| Section 10. The incoming sum at one column of a stitched pair. | [CrossBoundary](../lean/CrossBoundary.lean) | `Margin.Cross.stitch_cols` |
| Section 10. Row sums and all but one column sum force the last column sum. | [CrossBoundary](../lean/CrossBoundary.lean) | `Margin.Cross.restore_column` |
| Section 10. Two projected splits have equal counts at the switched position. | [CrossBoundary](../lean/CrossBoundary.lean) | `Margin.Cross.conserve` |
| Section 10. The reference mass is positive for legal margins. | [CrossDouble](../lean/CrossDouble.lean) | `Margin.Cross.ref_pos` |
| Section 10. The reference value squares when the order doubles. | [CrossDouble](../lean/CrossDouble.lean) | `Margin.Cross.ref_double` |
| Section 10. Normalized mass equals the original ratio. | [CrossDouble](../lean/CrossDouble.lean) | `Margin.Cross.ratio_total` |
| Section 10. A scaled permutation has normalized mass one. | [CrossDouble](../lean/CrossDouble.lean) | `Margin.Cross.Z_perm` |
| Section 10. Strictness given the non-strict bound at just the switched table. | [CrossDouble](../lean/CrossDouble.lean) | `Margin.Cross.strict_at_cell` |
| Section 10. Every non-permutation table of positive margin has a mixed entry. | [CrossEquality](../lean/CrossEquality.lean) | `Margin.Cross.mixed` |
| Section 10. Coefficient equality cases from a doubled-order bound. | [CrossEquality](../lean/CrossEquality.lean) | `Margin.Cross.coefficient_of_double` |
| Section 10. Each admissible product has mass at least C to the power k. | [CrossLoss](../lean/CrossLoss.lean) | `Margin.Cross.mass_floor` |
| Section 10. The two orientations of a disagreeing pair give a lower bound on the loss. | [CrossLoss](../lean/CrossLoss.lean) | `Margin.Cross.two_terms` |
| Section 10. Switching a mixed entry loses at least twice the reference mass. | [CrossLoss](../lean/CrossLoss.lean) | `Margin.Cross.switch_gap` |
| Section 10. The local mass of a blank slot equals one. | [CrossMass](../lean/CrossMass.lean) | `Margin.Cross.blank` |
| Section 10. Conversion between the product of local masses and the original summand. | [CrossMass](../lean/CrossMass.lean) | `Margin.Cross.mass_eq` |
| Section 10. Conversion between the sum of masses and the original total. | [CrossMass](../lean/CrossMass.lean) | `Margin.Cross.W_eq` |
| Section 10. Strict positivity of an admissible summand. | [CrossMass](../lean/CrossMass.lean) | `Margin.Cross.mass_pos` |
| Section 10. Nonnegativity of the total mass. | [CrossMass](../lean/CrossMass.lean) | `Margin.Cross.W_nonneg` |
| Section 10. Only the active sheet contributes to the product in a column pair. | [CrossMass](../lean/CrossMass.lean) | `Margin.Cross.single_column` |
| Section 10. Stitching two splits multiplies their masses. | [CrossMass](../lean/CrossMass.lean) | `Margin.Cross.mass_join` |
| Section 10. Exact agreement sum for the switched cover, following mariebks, note 2512019. | [CrossMass](../lean/CrossMass.lean) | `Margin.Cross.crossed_sum` |
| Section 10. The square of the total as a sum over all ordered pairs. | [CrossMass](../lean/CrossMass.lean) | `Margin.Cross.W_square` |
| Section 10. Exact membership criterion for the reconstructed split. | [CrossPairs](../lean/CrossPairs.lean) | `Margin.Cross.domains` |
| Section 10. Admissible lifted splits correspond to agreeing pairs. | [CrossPairs](../lean/CrossPairs.lean) | `Margin.Cross.paired` |
| Section 10. The ordered pair is determined by the lifted split. | [CrossPairs](../lean/CrossPairs.lean) | `Margin.Cross.stitch_inj` |
| Section 10. Every admissible lifted split has an agreeing preimage. | [CrossPairs](../lean/CrossPairs.lean) | `Margin.Cross.stitch_onto` |
| Section 10. Selecting a fixed number of layers from a marked subset. | [CrossRange](../lean/CrossRange.lean) | `Margin.Cross.sample` |
| Section 10. Every value satisfying the two capacity constraints occurs. | [CrossRange](../lean/CrossRange.lean) | `Margin.Cross.prescribed` |
| Section 10. A mixed entry admits two distinct counts. | [CrossRange](../lean/CrossRange.lean) | `Margin.Cross.two_values` |
| Section 10. Switching the selected position twice restores the original sheet. | [CrossSheets](../lean/CrossSheets.lean) | `Margin.Cross.wire_twice` |
| Section 10. Equivalent tests for the incoming and outgoing sheet labels. | [CrossSheets](../lean/CrossSheets.lean) | `Margin.Cross.wire_eq` |
| Section 10. Entry of a table stitched across two sheets. | [CrossSheets](../lean/CrossSheets.lean) | `Margin.Cross.stitch_at` |
| Section 10. Decomposing a sum over the double cover by base index. | [CrossSheets](../lean/CrossSheets.lean) | `Margin.Cross.sum_labels` |
| Section 10. Decomposing a product by sheet. | [CrossSheets](../lean/CrossSheets.lean) | `Margin.Cross.prod_labels` |
| Section 10. Switching the chosen position preserves the common margin. | [CrossSheets](../lean/CrossSheets.lean) | `Margin.Cross.lift_margins` |
| Section 9. Each right endpoint belongs to the positive ray. | [TiltBlock](../lean/TiltBlock.lean) | `Margin.Tilt.node_pos` |
| Section 9. Interpolation between adjacent right-endpoint grids. | [TiltBlock](../lean/TiltBlock.lean) | `Margin.Tilt.interlace` |
| Section 9. The summation-by-parts estimate on one unit interval. | [TiltBlock](../lean/TiltBlock.lean) | `Margin.Tilt.block_estimate` |
| Section 9. Comparison of the endpoint value with the discrete sum. | [TiltBlock](../lean/TiltBlock.lean) | `Margin.Tilt.block_tail` |
| Section 9. An explicit lower bound for the improvement between consecutive grids. | [TiltBlock](../lean/TiltBlock.lean) | `Margin.Tilt.improve` |
| Section 9. Monotonicity of right sums under one extra subdivision. | [TiltBlock](../lean/TiltBlock.lean) | `Margin.Tilt.block_order` |
| Section 9. Strict improvement on the first interval at a positive first increment. | [TiltBlock](../lean/TiltBlock.lean) | `Margin.Tilt.first_strict` |
| Section 9. Total number of complementary slots in a fixed row. | [TiltComplement](../lean/TiltComplement.lean) | `Margin.Tilt.remainder_sum` |
| Section 9. Counting the possible draws of m out of n layers. | [TiltCount](../lean/TiltCount.lean) | `Margin.Tilt.draws_card` |
| Section 9. Cardinality of each draw. | [TiltCount](../lean/TiltCount.lean) | `Margin.Tilt.draw_size` |
| Section 9. A legal split exists for every allowed margin. | [TiltCount](../lean/TiltCount.lean) | `Margin.Tilt.legal_nonempty` |
| Section 9. One-row binomial product bounds the multiplicity of a split. | [TiltCount](../lean/TiltCount.lean) | `Margin.Tilt.multiplicity` |
| Section 9. The total of the row multiplicities is at least the number of draws. | [TiltCount](../lean/TiltCount.lean) | `Margin.Tilt.total_choices` |
| Section 9. Derivative of the tilted logarithmic increment. | [TiltKernel](../lean/TiltKernel.lean) | `Margin.Tilt.gradient` |
| Section 9. Convexity of the increment after clipping below at zero. | [TiltKernel](../lean/TiltKernel.lean) | `Margin.Tilt.convex` |
| Section 9. Strict decrease of the raw logarithmic increment. | [TiltKernel](../lean/TiltKernel.lean) | `Margin.Tilt.strict_kernel` |
| Section 9. The clipped increment is nonincreasing. | [TiltKernel](../lean/TiltKernel.lean) | `Margin.Tilt.decreasing` |
| Section 9. Strict decrease from any positive clipped value. | [TiltKernel](../lean/TiltKernel.lean) | `Margin.Tilt.strict_clip` |
| Section 9. The logarithmic increment at a rational grid point. | [TiltKernel](../lean/TiltKernel.lean) | `Margin.Tilt.kernel_at` |
| Section 9. The size of each group in a selection of permutation layers. | [TiltLayers](../lean/TiltLayers.lean) | `Margin.Tilt.piece_size` |
| Section 9. Permutation decomposition expressed as a partition at each row. | [TiltLayers](../lean/TiltLayers.lean) | `Margin.Tilt.layers` |
| Section 9. Selected entries are the group sizes without clipping. | [TiltLayers](../lean/TiltLayers.lean) | `Margin.Tilt.pick_val` |
| Section 9. Any m selected layers have all margins equal to m. | [TiltLayers](../lean/TiltLayers.lean) | `Margin.Tilt.pick_margins` |
| Section 9. Each selected group lies in the corresponding full group. | [TiltLayers](../lean/TiltLayers.lean) | `Margin.Tilt.piece_le` |
| Section 9. Selected layers give an admissible split. | [TiltLayers](../lean/TiltLayers.lean) | `Margin.Tilt.pick_legal` |
| Section 9. The selected set of layers can be recovered at any row. | [TiltLayers](../lean/TiltLayers.lean) | `Margin.Tilt.recover` |
| Section 9. A contributing monomial inherits the one-exceptional-row support condition. | [TiltNumerical](../lean/TiltNumerical.lean) | `Margin.Tilt.support_mono` |
| Section 9. Strictness for a mixed exceptional row without any order restriction. | [TiltOne](../lean/TiltOne.lean) | `Margin.Tilt.impure_strict` |
| Section 9. Strictness away from scaled permutations in the one-exceptional-row class. | [TiltOne](../lean/TiltOne.lean) | `Margin.Tilt.W_strict` |
| Section 9. Coefficient inequality and equality criterion with one arbitrary row. | [TiltOne](../lean/TiltOne.lean) | `Margin.Tilt.one_coefficient` |
| Section 9. The chosen geometric tilt is positive. | [TiltPeak](../lean/TiltPeak.lean) | `Margin.Tilt.tilt_pos` |
| Section 9. The chosen geometric tilt is less than one. | [TiltPeak](../lean/TiltPeak.lean) | `Margin.Tilt.tilt_lt` |
| Section 9. All log increments through the mode are positive. | [TiltPeak](../lean/TiltPeak.lean) | `Margin.Tilt.before` |
| Section 9. Every increment past the mode is negative. | [TiltPeak](../lean/TiltPeak.lean) | `Margin.Tilt.after` |
| Section 9. Clipping is exact up through the unique mode. | [TiltPeak](../lean/TiltPeak.lean) | `Margin.Tilt.at_mode` |
| Section 9. A clipped sum extending past the mode equals the value at that mode. | [TiltPeak](../lean/TiltPeak.lean) | `Margin.Tilt.saturate` |
| Section 9. The selected count uniquely maximizes the tilted log coefficient. | [TiltPeak](../lean/TiltPeak.lean) | `Margin.Tilt.unique_mode` |
| Section 9. Strict gain relative to every smaller positive grid size. | [TiltPeak](../lean/TiltPeak.lean) | `Margin.Tilt.strong_average` |
| Section 9. The supporting plane is strict inside the strip. | [TiltPlane](../lean/TiltPlane.lean) | `Margin.Tilt.strict_middle` |
| Section 9. The supporting plane touches the right boundary only at the prescribed mode. | [TiltPlane](../lean/TiltPlane.lean) | `Margin.Tilt.strict_boundary` |
| Section 9. The supporting plane touches the left boundary only at the origin. | [TiltPlane](../lean/TiltPlane.lean) | `Margin.Tilt.strict_zero` |
| Section 9. Strict separation away from the two contact points. | [TiltPlane](../lean/TiltPlane.lean) | `Margin.Tilt.slack_strict` |
| Section 9. Nonnegativity and exact zeros of the plane error. | [TiltPlane](../lean/TiltPlane.lean) | `Margin.Tilt.slack_plane` |
| Section 9. The product log gap equals the sum of the individual plane errors. | [TiltProduct](../lean/TiltProduct.lean) | `Margin.Tilt.log_difference` |
| Section 9. A full entry exhausts its row. | [TiltPure](../lean/TiltPure.lean) | `Margin.Tilt.pure_unique` |
| Section 9. Pure rows give a scaled permutation by Hall's theorem. | [TiltPure](../lean/TiltPure.lean) | `Margin.Tilt.pure_scaled` |
| Section 9. A pure row has support of size at most two. | [TiltPure](../lean/TiltPure.lean) | `Margin.Tilt.pure_support` |
| Section 9. Every row but the distinguished row cancels in the normalized weight. | [TiltPure](../lean/TiltPure.lean) | `Margin.Tilt.mass_one_row` |
| Section 9. The reference mass is the scaled lower bound in the original units. | [TiltPure](../lean/TiltPure.lean) | `Margin.Tilt.ref_value` |
| Section 9. Scaled permutation matrices attain the reference mass. | [TiltPure](../lean/TiltPure.lean) | `Margin.Tilt.W_perm` |
| Section 9. Positivity of one row product. | [TiltRow](../lean/TiltRow.lean) | `Margin.Tilt.row_pos` |
| Section 9. Clearing the complementary denominators in a row. | [TiltRow](../lean/TiltRow.lean) | `Margin.Tilt.cancel_row` |
| Section 9. A row product dominates C times the layer multiplicity, strictly on mixed rows. | [TiltRow](../lean/TiltRow.lean) | `Margin.Tilt.row_comparison` |
| Section 9. Entries off the positive support vanish. | [TiltSparse](../lean/TiltSparse.lean) | `Margin.Tilt.off_zero` |
| Section 9. The support carries the full row margin. | [TiltSparse](../lean/TiltSparse.lean) | `Margin.Tilt.active_margin` |
| Section 9. The support carries the full split margin. | [TiltSparse](../lean/TiltSparse.lean) | `Margin.Tilt.active_split` |
| Section 9. The product may be restricted to the positive support. | [TiltSparse](../lean/TiltSparse.lean) | `Margin.Tilt.active_row` |
| Section 9. Reciprocity of the two ratios on a two-entry row. | [TiltSparse](../lean/TiltSparse.lean) | `Margin.Tilt.reciprocal` |
| Section 9. A row of support at most two contributes exactly C squared. | [TiltSparse](../lean/TiltSparse.lean) | `Margin.Tilt.sparse_row` |
| Section 9. Transposition preserves admissible splits. | [TiltTranspose](../lean/TiltTranspose.lean) | `Margin.Tilt.transpose_split` |
| Section 9. The full weighted sum is invariant under transposition. | [TiltTranspose](../lean/TiltTranspose.lean) | `Margin.Tilt.transpose_total` |
| Section 9. A transposed scaled permutation uses the inverse permutation. | [TiltTranspose](../lean/TiltTranspose.lean) | `Margin.Tilt.transpose_scaled` |
| Section 9. The ratio of two adjacent binomial coefficients. | [TiltWindow](../lean/TiltWindow.lean) | `Margin.Tilt.choose_ratio` |
| Section 9. One-step difference of the tilted log coefficient. | [TiltWindow](../lean/TiltWindow.lean) | `Margin.Tilt.step` |
| Section 9. A finite logarithmic sum for the tilted coefficient. | [TiltWindow](../lean/TiltWindow.lean) | `Margin.Tilt.value_eq` |
| Section 9. Enlarging a clipped window cannot lower its sum. | [TiltWindow](../lean/TiltWindow.lean) | `Margin.Tilt.window_mono` |
| Section 9. The clipped window majorizes the original partial sum. | [TiltWindow](../lean/TiltWindow.lean) | `Margin.Tilt.value_le` |
| Section 9. Partition into equal grids on consecutive unit intervals. | [TiltWindow](../lean/TiltWindow.lean) | `Margin.Tilt.window_blocks` |
| Section 9. Normalized clipped sums at consecutive resolutions. | [TiltWindow](../lean/TiltWindow.lean) | `Margin.Tilt.average_order` |
| Section 9. Strict comparison of averages at the last refinement. | [TiltWindow](../lean/TiltWindow.lean) | `Margin.Tilt.average_strict` |
| Section 9. Normalized clipped sums at arbitrary ordered resolutions. | [TiltWindow](../lean/TiltWindow.lean) | `Margin.Tilt.average_mono` |

## Manuscript arguments outside the comparison

| Passage | Evidence and limits |
| --- | --- |
| Theorem 1.1, independent higher-order proof | Sections 2–7 prove the conclusion by stability and exact calculations. The all-order derivation of the same conclusion uses a different argument in Lean 4.33.1. |
| Section 1, variational expression (1.5) | The coefficient formula and expected permutation-lift interpretation are checked in the separate build. Identification with the variational formula uses the literature discussed in Section 8. |
| Lemma 2.1 and (2.1), (2.2) | The sampling identity, the polarization argument on a forest and the capacity of the resulting polynomial are on paper. |
| Lemma 2.2 beyond the scalar implication | Preservation of real stability and the implication from stability to the determinant condition are on paper. The scalar proof allows zero coefficients by perturbation. |
| Lemma 3.1 and Propositions 3.2 and 3.3 | The conditional expectation, rescaling, the two ways of matching positions and the bounds after reserving an edge or row are on paper. |
| Lemma 3.4 | Binet’s formula, the estimate for the interpolated mass and the upper bound on g are used on paper. |
| Lemma 4.1 beyond the scalar estimates | The greedy forest, its prefix ranks and the removal of negative weights are on paper. The Lean summation lemma takes prefix dominance as a hypothesis. |
| Lemma 4.2 and Theorem 1.1(2) | The probability bounds, the two cases according to the largest distance from 0 or 1, the tangent argument for real D and the explicit cutoffs are on paper. |
| Section 5 in order three | The graph choice, the four cases and strictness are on paper. Figure 1 illustrates the graph. The small tests in check_three.py are supplemental. |
| Lemma 6.1 and the reduction in Section 6 | The Poisson and binomial comparison, the derivatives, and the grid and truncation argument are on paper. The audited scalar inequalities are listed separately. |
| Section 7 and Tables 1 and 2 | Two separate Python implementations check the finite bounds and exceptional matrices with exact arithmetic. The decomposition into permutations is proved in Lean. Enumeration and logarithm estimates are outside Lean. |
| Corollary 8.1, independent higher-order proof | The deduction from a sharp coefficient comparison is formalized. The separate all-order proof uses the switch and the earlier theorem. |
| Corollary 1.2 and (8.1), variational interpretation | The separate build proves convergence to the infimum of each positive tail. The alternative argument using the Gurvits lower bound and the limsup formula and the identification with the Bethe permanent are on paper. |
| Section 8 on doubling | The grouped-summand counterexample is on paper and checked by check_recursions.py. Section 10 compares whole sums by switching one entry. It does not require a termwise comparison. |

[Applications of the earlier theorem](lean-bridge.md) · [Finite calculations](../computations/README.md) · [Attribution](contributions.md) · [Reproduction guide](reproducibility.md)
