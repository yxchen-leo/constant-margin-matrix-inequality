# A coefficient inequality for finite-cover Bethe permanents

**Chen Yanxi** · Lean 4.35.0 · [Release v1.2.0](https://github.com/yxchen-leo/constant-margin-matrix-inequality/releases/tag/v1.2.0) · [Manuscript](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/236b3531a4f0ab61c671c681ef1fe0ce85e42ba5/output/pdf/ConstantMarginInequality.pdf) · [Complete development](https://github.com/yxchen-leo/constant-margin-matrix-inequality/tree/236b3531a4f0ab61c671c681ef1fe0ce85e42ba5)

[Statement file](lean/Challenge.lean) · [Solutions](lean/Solution.lean) · [Comparator](lean/comparator.json) · [Metadata](formalization.yaml) · [Paper correspondence](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/236b3531a4f0ab61c671c681ef1fe0ce85e42ba5/docs/theorem-map.md)

For constant-margin matrices, we prove the sharp rational comparison in every order with one row of unrestricted support and at most two positive entries in every other row. We also characterize equality for numerical evaluations on these supports. For arbitrary support we give an exact identity and a uniform quantitative lower bound for the loss from switching one mixed cell between two copies.

## Why the switch matters

Let $B$ be a square matrix of nonnegative integers with all margins $n$, and take $0<m<n$. Switching the two copies of an entry between the two column sets doubles the order. Pairs of splits survive exactly when they agree at that entry. A mixed entry admits two distinct counts. The weight of just two missing ordered pairs already gives (10.2). The one-sided binomial bound also gives a comparison by counting labelled permutation layers in the presence of one exceptional row.

## Domain of the switch identity

The identity before normalization assumes only $m \le n$. For a cell with entry $b$ and split count $a$, the denominator is $\binom{n-b}{m-a}$, with natural subtraction truncated at zero. In Lean a rational quotient with denominator zero is zero. If every margin of $B$ is $n$, every admissible split satisfies $m-a \le n-b$. Thus all these denominators are positive by `Margin.positiveDenom`, also after switching since `Margin.Cross.lift_margins` preserves the margins.

## Compared statements

* `Margin.Tilt.product_ceiling` — Lemma 9.1. Let m and r be positive integers and d a nonnegative integer. For nonnegative integer pairs with totals dm and dr and each xᵢ ≤ m, the product of choose(xᵢ + yᵢ, xᵢ) is at most choose(m + r, m) to the power d. Equality holds exactly when each pair is (0, 0) or (m, r).

* `Margin.Tilt.one_exception` — Theorem 9.3. Let 0 < m < n and let a square nonnegative integer matrix of order k have all margins n. If every row except possibly one has at most two positive entries, the rational sum is at least choose(n, m) to the power 2k − k². Equality holds precisely at n times a permutation matrix.

* `Margin.Tilt.numerical` — Application after Theorem 9.3. For positive integers m and l and a nonnegative real matrix X, suppose every row except possibly one has at most two positive entries. The polynomial at m + l evaluated at X is at most the product of the evaluations at m and at l. Equality holds precisely when the support admits at most one perfect matching.

* `Margin.Cross.loss_exact` — Equation (10.1) before normalization. For any square nonnegative integer table and m ≤ n, the loss from switching one cell between two copies is the total mass of ordered pairs of admissible splits with different counts at that cell. Division by zero gives zero. All denominators are positive when the common margin is n.

* `Margin.Cross.normalized_gap` — Equation (10.2). Let 0 < m < n and let the nonnegative integer matrix B of order k have all margins n. At any entry strictly between zero and n, the square of the normalized sum exceeds the switched normalized sum by at least 2 divided by choose(n, m) to the power 2k, with no support restriction.

The submitted results have no unproved hypotheses beyond those in their statements. The support restriction belongs to the row and numerical results. The switch bound is unconditional on the support and compares two normalized sums. Turning that bound into Theorem 1.3 of the paper for every support needs a non-strict coefficient comparison at twice the order. The separate Lean 4.33.1 build in the source release supplies it via HKV.coefficientwise by yukiiqwq245. The all-order application, the higher-order argument by real stability and the Section 7 calculations are outside the five selected statements.

The argument credits the [prior non-strict bound](https://github.com/yukiiqwq245/Math/blob/da72eb5945121186f9d72424a25da563e4517c8f/Conjecture28/HKV28/Conjecture28.lean#L17-L20). On the [MO 198423 board](https://lefttosolve.com/p/mo-198423/), `mariebks` described the one-edge sum of squares in [note 2512019](https://lefttosolve.com/api/desk/board?problem=mo-198423&since=2512018) and the conservation argument for a single vertex in [note 2512496](https://lefttosolve.com/api/desk/board?problem=mo-198423&since=2512495). The non-strict comparison for row complements is due to `yuka30240` in [note 2762309](https://lefttosolve.com/api/desk/board?problem=mo-198423&since=2762308). Each link opens the board data at the cited note. The product lemma imposes no separate cap on the second coordinate and characterizes equality.

## Verification

The only allowed axioms are `Classical.choice`, `Quot.sound` and `propext`. The independent statement file imports no proof modules. Its five placeholders specify the questions. The solution supplies the proofs. All proof modules and pinned dependencies match the source release. This branch narrows the independent challenge and comparator from 42 to five results. The audit covers 185 declarations in both places.

From the repository root, with Git and elan installed, run the following commands. The final command uses Linux with bubblewrap and user namespaces enabled.

```sh
cd lean
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

For the full 42-statement comparison, additional axiom reports and portable replay, use the [verification instructions](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/236b3531a4f0ab61c671c681ef1fe0ce85e42ba5/docs/reproducibility.md) in the source release. The [workflow](.github/workflows/palomar.yml) calls the full Palomar mechanical preflight.

## Authorship and use

Chen Yanxi is the author and maintainer. OpenAI Codex assisted extensively in research, proof development, writing and validation. [Contributions](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/236b3531a4f0ab61c671c681ef1fe0ce85e42ba5/docs/contributions.md) and [formalization.yaml](formalization.yaml) record the sources, earlier results and model attribution. Independent peer review is unconfirmed and priority is unknown.

The contents of this branch are distributed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for attribution. The manuscript retains its separate copyright.
