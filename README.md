# A coefficient inequality for finite-cover Bethe permanents

**Chen Yanxi** · Lean 4.35.0 · [Release v1.2.0](https://github.com/yxchen-leo/constant-margin-matrix-inequality/releases/tag/v1.2.0) · [Manuscript](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/236b3531a4f0ab61c671c681ef1fe0ce85e42ba5/output/pdf/ConstantMarginInequality.pdf) · [Complete development](https://github.com/yxchen-leo/constant-margin-matrix-inequality/tree/236b3531a4f0ab61c671c681ef1fe0ce85e42ba5)

[Statement file](lean/Challenge.lean) · [Solutions](lean/Solution.lean) · [Comparator](lean/comparator.json) · [Metadata](formalization.yaml) · [Paper correspondence](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/236b3531a4f0ab61c671c681ef1fe0ce85e42ba5/docs/theorem-map.md)

Let $B$ be a square nonnegative integer matrix of positive order $k$ with every margin equal to $n$, and take integers $0<m<n$. Sum the products of the ratios $\binom{B_{ij}}{A_{ij}}/\binom{n-B_{ij}}{m-A_{ij}}$ over tables $0\le A\le B$ of margins $m$. When all rows except possibly one have at most two positive entries, or the analogous column condition holds, this sum is at least ${\binom{n}{m}}^{2k-k^2}$. Equality holds exactly for $n$ times a permutation matrix.

For nonnegative real matrices satisfying the row condition, the degree $m+l$ evaluation is at most the product of the degree $m$ and $l$ evaluations for all positive $m,l$. Equality means that at most one perfect matching is supported, including the case of none. The rooted evaluations converge to the infimum of every positive tail. We prove these statements also in orders one and two and give general criteria under explicit hypotheses.

## Why the switch matters

Let $B$ be a square matrix of nonnegative integers with all margins $n$, and take $0<m<n$. Switching the two copies of an entry between the two column sets doubles the order. Pairs of splits survive exactly when they agree at that entry. A mixed entry admits two distinct counts. The weight of just two missing ordered pairs already gives (10.2). The one-sided binomial bound also gives a comparison by counting labelled permutation layers in the presence of one exceptional row.

## Domain of the switch identity

The identity before normalization assumes only $m \le n$. For a cell with entry $b$ and split count $a$, the denominator is $\binom{n-b}{m-a}$, with natural subtraction truncated at zero. In Lean a rational quotient with denominator zero is zero. If every margin of $B$ is $n$, every admissible split satisfies $m-a \le n-b$. Thus all these denominators are positive by `Margin.positiveDenom`, also after switching since `Margin.Cross.lift_margins` preserves the margins.

## Exact scope of the all-order statements

Write $S(B)$ for the rational sum above. Under the margin condition, $Z(B)=S(B)/{\binom{n}{m}}^{2k-k^2}$ equals the split mass divided by the reference mass. At every entry strictly between zero and $n$, $Z(B)^2$ exceeds the switched normalized value by at least $2/{\binom{n}{m}}^{2k}$. This estimate needs no restriction on support. In the last three comparisons the hypothesis <code>doubledBound</code> requires the weak rational comparison for **every** table of order $2k$ with margins $n$. It yields the strict gap off scaled permutations, the equality criterion and the corresponding numerical statement. For the numerical inequality the margins are $m+l$.

The [separate Lean 4.33.1 application](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/236b3531a4f0ab61c671c681ef1fe0ce85e42ba5/docs/lean-bridge.md) supplies that input from an earlier theorem of yukiiqwq245. This Lean 4.35.0 project keeps it as a hypothesis. The scalar estimates for the capacity argument do not formalize the entire real-stability proof. The finite enumerations and the identification with the variational Bethe permanent are outside this comparison.

The argument credits the [prior non-strict bound](https://github.com/yukiiqwq245/Math/blob/da72eb5945121186f9d72424a25da563e4517c8f/Conjecture28/HKV28/Conjecture28.lean#L17-L20). On the [MO 198423 board](https://lefttosolve.com/p/mo-198423/), `mariebks` described the one-edge sum of squares in [note 2512019](https://lefttosolve.com/api/desk/board?problem=mo-198423&since=2512018) and the conservation argument for a single vertex in [note 2512496](https://lefttosolve.com/api/desk/board?problem=mo-198423&since=2512495). The non-strict comparison for row complements is due to `yuka30240` in [note 2762309](https://lefttosolve.com/api/desk/board?problem=mo-198423&since=2762308). Each link opens the board data at the cited note. The product lemma imposes no separate cap on the second coordinate and characterizes equality.

## Independent statements

This v2 candidate compares all 42 statements from the [full configuration](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/236b3531a4f0ab61c671c681ef1fe0ce85e42ba5/lean/comparator.json). [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000085&version=1) compared 5. The 37 additional statements were previously included in the auxiliary axiom audit. The [audit list](lean/audit.json) retains 143 supporting declarations. All proof modules and dependency pins match the linked source. The only additions to the independent statement source are definition docstrings.

Each row links to the full Lean proposition and its proof. The summaries identify the corresponding arguments. All parameters, hypotheses and endpoint conventions appear in the linked statements.

| No. | Statement | Paper and scope | Proof |
| --- | --- | --- | --- |
| 1 | [`MatchingSlot.contract`](lean/Challenge.lean#L114-L119) | Lemma 2.2. The capacity estimate from a scalar lower bound and AD ≤ BC, including zeros. | [Lean](lean/MatchingSlot.lean#L69) |
| 2 | [`ForestCharge.component`](lean/Challenge.lean#L126-L130) | Lemma 4.1. Sum of 2x − x² on one component given size and mass bounds. | [Lean](lean/ForestCharge.lean#L40) |
| 3 | [`ForestCharge.residual`](lean/Challenge.lean#L132-L137) | Equation (4.1) from the prefix bounds for decreasing weights with nonnegative final value. | [Lean](lean/ForestCharge.lean#L85) |
| 4 | [`ForestCharge.four_rows`](lean/Challenge.lean#L139-L142) | Equation (6.1) by summing the four omitted-row bounds. | [Lean](lean/ForestCharge.lean#L96) |
| 5 | [`ForestCharge.curvature`](lean/Challenge.lean#L144-L146) | Section 6. Positivity of the final lower bound on the second derivative for r ≤ m, t > 0 and l ≤ 7/10. | [Lean](lean/ForestCharge.lean#L104) |
| 6 | [`CoverMass.profile`](lean/Challenge.lean#L154-L160) | Equation (1.4) for one summand on a finite index type under the complementary bounds. | [Lean](lean/CoverMass.lean#L48) |
| 7 | [`TailLimit.log_limit`](lean/Challenge.lean#L167-L172) | Corollary 1.2. Limit of log P(n) divided by n, given the exponential lower bound and the product comparison on a tail. | [Lean](lean/TailLimit.lean#L70) |
| 8 | [`Margin.positiveDenom`](lean/Challenge.lean#L183-L186) | Equation (1.1). If m ≤ n and the table has every margin equal to n, all cell denominators of each admissible split are positive. | [Lean](lean/MatrixBridge.lean#L37) |
| 9 | [`Margin.symmetric`](lean/Challenge.lean#L188-L190) | Complementation preserves the unnormalized sum in (1.1). | [Lean](lean/MatrixBridge.lean#L221) |
| 10 | [`Margin.profileSum`](lean/Challenge.lean#L192-L195) | Equation (1.4). The normalized rational sum equals convolution divided by the coefficient. | [Lean](lean/MatrixBridge.lean#L58) |
| 11 | [`Margin.comparison`](lean/Challenge.lean#L197-L200) | Equivalence of the unnormalized problem and comparison of the coefficients, using integer exponents. | [Lean](lean/MatrixBridge.lean#L65) |
| 12 | [`Margin.unique_matrix`](lean/Challenge.lean#L202-L204) | Each admissible matrix has exactly one bounded encoding. | [Lean](lean/MatrixBridge.lean#L73) |
| 13 | [`Margin.expansion`](lean/Challenge.lean#L206-L210) | Equation (1.4). Product of the two finite evaluations as a sum with convolution coefficients. | [Lean](lean/MatrixBridge.lean#L161) |
| 14 | [`Margin.pointwise`](lean/Challenge.lean#L212-L216) | Section 8. Product inequality at a nonnegative matrix from the rational bounds on its support. | [Lean](lean/MatrixBridge.lean#L184) |
| 15 | [`Margin.perm_equality`](lean/Challenge.lean#L218-L220) | Theorem 1.1. Equality for every scaled permutation in any order. | [Lean](lean/SmallOrders.lean#L42) |
| 16 | [`Margin.totalTwo`](lean/Challenge.lean#L222-L224) | Section 5. Exact order-two sum of one plus the minimum of M, N−M, b and N−b. | [Lean](lean/SmallOrders.lean#L122) |
| 17 | [`Margin.orderTwo`](lean/Challenge.lean#L226-L228) | Section 5. Order-two bound with equality exactly at b = 0 or b = N. | [Lean](lean/SmallOrders.lean#L133) |
| 18 | [`Margin.smallOrders`](lean/Challenge.lean#L230-L235) | Theorem 1.1(1). Rational catalogue inequality with the additional restriction k ≤ 2. | [Lean](lean/SmallOrders.lean#L143) |
| 19 | [`Margin.numericalSmall`](lean/Challenge.lean#L237-L240) | Corollary 8.1. Numerical product inequality in orders one and two. | [Lean](lean/SmallOrders.lean#L155) |
| 20 | [`Margin.decompose`](lean/Challenge.lean#L242-L245) | Section 7. Decomposition of an integer matrix of common margin n into n supported permutation matrices. | [Lean](lean/Support.lean#L49) |
| 21 | [`Margin.zero_eval`](lean/Challenge.lean#L247-L248) | Section 8. All positive degrees vanish in the absence of a supported perfect matching. | [Lean](lean/Support.lean#L88) |
| 22 | [`Margin.evaluated_sharp`](lean/Challenge.lean#L250-L255) | Corollary 8.1. Product comparison and its equality criterion from the sharp coefficient hypotheses on the support. | [Lean](lean/Support.lean#L132) |
| 23 | [`Margin.sharpSmall`](lean/Challenge.lean#L257-L259) | Theorem 1.1(1). Sharp coefficient statement on the support for k = 1 or 2. | [Lean](lean/Support.lean#L180) |
| 24 | [`Margin.evaluated_small`](lean/Challenge.lean#L261-L266) | Corollary 8.1 with the equality criterion unconditionally for k = 1 or 2 and nonnegative matrices. | [Lean](lean/Support.lean#L188) |
| 25 | [`Margin.scaled_coeff`](lean/Challenge.lean#L268-L269) | Section 8. Every scaled permutation has coefficient one. | [Lean](lean/Support.lean#L204) |
| 26 | [`Margin.matching_bound`](lean/Challenge.lean#L271-L273) | Section 8. Exponential lower bound from any one permutation in a nonnegative matrix. | [Lean](lean/Support.lean#L215) |
| 27 | [`Margin.positive_iff`](lean/Challenge.lean#L275-L277) | At any positive margin the evaluation at a nonnegative matrix is positive exactly when there is a supported perfect matching. | [Lean](lean/Support.lean#L224) |
| 28 | [`Margin.from_coefficients`](lean/Challenge.lean#L281-L285) | Corollary 1.2. Convergence to the infimum from index L given all supported comparisons with both indices at least L. | [Lean](lean/CoverLimit.lean#L64) |
| 29 | [`Margin.limit_small`](lean/Challenge.lean#L287-L289) | Corollary 1.2. Convergence to the infimum of any positive tail for nonnegative matrices in orders one and two. | [Lean](lean/CoverLimit.lean#L75) |
| 30 | [`Margin.from_limsup`](lean/Challenge.lean#L291-L297) | Corollary 1.2. Convergence and every tail infimum from a global lower bound, eventual upper boundedness and a limsup equal to that lower bound. | [Lean](lean/CoverLimit.lean#L81) |
| 31 | [`Margin.Tilt.product_ceiling`](lean/Challenge.lean#L374-L379) | Lemma 9.1. Let m and r be positive integers and d a nonnegative integer. For nonnegative integer pairs with totals dm and dr and each xᵢ ≤ m, the product of choose(xᵢ + yᵢ, xᵢ) is at most choose(m + r, m) to the power d. Equality holds exactly when each pair is (0, 0) or (m, r). | [Lean](lean/TiltProduct.lean#L41) |
| 32 | [`Margin.Tilt.complement_product`](lean/Challenge.lean#L387-L392) | Proposition 9.2. Sharp row-complement inequality, extending yuka30240, note 2762309. | [Lean](lean/TiltComplement.lean#L32) |
| 33 | [`Margin.Tilt.one_exception`](lean/Challenge.lean#L399-L403) | Theorem 9.3. Let 0 < m < n and let a square nonnegative integer matrix of order k have all margins n. If every row except possibly one has at most two positive entries, the rational sum is at least choose(n, m) to the power 2k − k². Equality holds precisely at n times a permutation matrix. | [Lean](lean/TiltOne.lean#L67) |
| 34 | [`Margin.Tilt.one_column`](lean/Challenge.lean#L405-L409) | Theorem 9.3. The rational comparison and its equality criterion when every column except possibly one has at most two positive entries. | [Lean](lean/TiltTranspose.lean#L43) |
| 35 | [`Margin.Tilt.numerical`](lean/Challenge.lean#L415-L420) | Application after Theorem 9.3. For positive integers m and l and a nonnegative real matrix X, suppose every row except possibly one has at most two positive entries. The polynomial at m + l evaluated at X is at most the product of the evaluations at m and at l. Equality holds precisely when the support admits at most one perfect matching. | [Lean](lean/TiltNumerical.lean#L37) |
| 36 | [`Margin.Tilt.limit`](lean/Challenge.lean#L422-L424) | Section 9 and Corollary 1.2. For a nonnegative matrix with at most two nonzero entries per row outside one distinguished row, the rooted evaluations converge to the infimum on each positive tail. | [Lean](lean/TiltNumerical.lean#L45) |
| 37 | [`Margin.Cross.cell_values`](lean/Challenge.lean#L435-L438) | Lemma 10.1. For m ≤ n and margins n, the attainable split counts at an entry b are exactly the integers from max(0,m+b−n) to min(m,b). | [Lean](lean/CrossRange.lean#L52) |
| 38 | [`Margin.Cross.loss_exact`](lean/Challenge.lean#L440-L443) | Equation (10.1) before normalization. For any square nonnegative integer table and m ≤ n, the loss from switching one cell between two copies is the total mass of ordered pairs of admissible splits with different counts at that cell. Division by zero gives zero. All denominators are positive when the common margin is n. | [Lean](lean/CrossLoss.lean#L30) |
| 39 | [`Margin.Cross.normalized_gap`](lean/Challenge.lean#L445-L448) | Equation (10.2). Let 0 < m < n and let the nonnegative integer matrix B of order k have all margins n. At any entry strictly between zero and n, the square of the normalized sum exceeds the switched normalized sum by at least 2 divided by choose(n, m) to the power 2k, with no support restriction. | [Lean](lean/CrossDouble.lean#L46) |
| 40 | [`Margin.Cross.gap_of_double`](lean/Challenge.lean#L450-L454) | Theorem 1.3. Under the order 2k comparison, every table of margins n other than a scaled permutation has a strict gap for 0 < m < n. The squared normalized ratio is at least 1 + 2 / choose(n,m)^(2k). | [Lean](lean/CrossEquality.lean#L35) |
| 41 | [`Margin.Cross.equality_of_double`](lean/Challenge.lean#L456-L460) | Theorem 1.3. Under the order 2k comparison, for margins n and 0 < m < n the rational lower bound holds with equality precisely at scaled permutations. | [Lean](lean/CrossEquality.lean#L42) |
| 42 | [`Margin.Cross.evaluation_of_double`](lean/Challenge.lean#L462-L467) | Section 10 and Corollary 8.1. For nonnegative X and positive m and l, the doubled-order bound at m and m+l implies the numerical inequality with equality iff at most one perfect matching is supported. | [Lean](lean/CrossEquality.lean#L59) |

## Verification

The independent statement module imports only Mathlib. Its 42 placeholders specify the obligations and do not enter the proof graph. The permitted axioms are Classical.choice, Quot.sound and propext. Use Linux with bubblewrap and user namespaces for the final command.

~~~sh
cd lean
lake exe cache get
lake build Solution Challenge Audit
lake comparator --config comparator.json
~~~

The [source release](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/236b3531a4f0ab61c671c681ef1fe0ce85e42ba5/docs/reproducibility.md) includes separate axiom checks and instructions for kernel replay. The [workflow](.github/workflows/palomar.yml) runs the full Palomar preflight.

## Authorship and use

Chen Yanxi is the author and maintainer. OpenAI Codex assisted extensively in research, proof development, writing and validation. [Contributions](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/236b3531a4f0ab61c671c681ef1fe0ce85e42ba5/docs/contributions.md) and [formalization.yaml](formalization.yaml) record the sources, earlier results and model attribution. Independent peer review is unconfirmed and priority is unknown.

The contents of this branch are distributed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for attribution. The manuscript retains its separate copyright.
