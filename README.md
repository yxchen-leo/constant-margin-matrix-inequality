# A coefficient inequality for finite-cover Bethe permanents

**Chen Yanxi** · [Version 1.3.0](https://github.com/yxchen-leo/constant-margin-matrix-inequality/releases/tag/v1.3.0) · 28 pages · 29 December 2026

[Paper (PDF)](output/pdf/ConstantMarginInequality.pdf) · [TeX](paper/main.tex) · [Reproduction](docs/reproduction.md) · [Theorem map](docs/theorem-map.md) · [All-order proof](docs/lean-bridge.md) · [Attribution](docs/contributions.md) · [Releases](https://github.com/yxchen-leo/constant-margin-matrix-inequality/releases)

Let $P_n(X)$ be the expected permanent of a permutation lift of a square matrix $X$ of indeterminates. In a lift, each entry becomes a block equal to that entry times an independent uniform $n\times n$ permutation matrix. The question is how the coefficients change when the lift degree is split.

## The gap in all orders

**Theorem 1.3.** Fix an order $k\ge1$ and positive integers $u,v$. Put $N=u+v$ and $C=\binom Nu$. For a nonnegative integer matrix $B$ with all row and column sums $N$, let $Z$ be the ratio of the coefficient of $X^B$ in $P_uP_v$ to its coefficient in $P_N$. This is the normalized rational sum in [MathOverflow 198423](https://mathoverflow.net/questions/198423), with $M=u$. A scaled permutation matrix has $Z=1$. For every other $B$,

$$
 Z^2\ge 1+\frac{2}{C^{2k}}.
$$

Thus every coefficient of $P_uP_v-P_N$ is nonnegative. Among matrices with the specified margins it vanishes exactly at scaled permutations. For nonnegative numerical $X$, equality $P_u(X)P_v(X)=P_N(X)$ holds exactly when the support of $X$ admits at most one perfect matching.

The [earlier theorem by yukiiqwq245](https://github.com/yukiiqwq245/Math/blob/da72eb5945121186f9d72424a25da563e4517c8f/Conjecture28/HKV28/Conjecture28.lean#L17-L20) proves the non-strict coefficient comparison. To get the gap we switch one entry between two copies of $B$. Only pairs of splits that agree there survive. Section 10 bounds the lost weight, then uses the earlier theorem on the switched matrix of order $2k$. [Appendix A](paper/sections/11-comparison.tex) explains the prior argument. [AllMargins](lean/AllMargins.lean) implements it locally and [ApplyDouble](lean/ApplyDouble.lean) applies it in the same Lean 4.35.0 build. The exported gap, equality and evaluation theorems have no doubled-order premise.

**Theorem 9.3.** If every row except possibly one has at most two positive entries, the inequality and equality criterion also follow by counting sets of permutation layers. The same is true for columns. This proof uses the sharp binomial product bound in Lemma 9.1 and needs no earlier coefficient comparison.

This answers the product comparison in [Huang, Kashyap and Vontobel, Conjecture 28, version 4](https://arxiv.org/pdf/2306.02280v4#page=11) when the denominator in that formulation is positive. The product form also covers zero permanents.

## A separate proof by real stability

**Theorem 1.1 and Corollary 8.1.** The proof in Sections 2–8 establishes the comparison and equality criteria in orders one through four for all positive margins.

For $k\ge4$, let $3\le D\le k$ bound the number of positive entries in each row of the exponent matrix $B$. The coefficient difference is nonnegative with the same equality criterion whenever

$$
\min(u,v)\ge\max\left\lbrace 3,\frac{k}{2},\frac{k^2}{\pi(k-1)}
\left(\frac{D}{D-1}\right)^{(k-1)(D-1)^2/D}\right\rbrace.
$$

At order four the first part already covers all margins. For a bound on all coefficients take $D=k$. For the numerical inequality and its equality criterion, use a bound $D$ on the number of positive entries per row of $X$. For example, the cutoff is 35 at order five, falling to 18 for exponent matrices with at most three positive entries per row. The paper also proves a forest criterion and gives an exact obstruction to a proposed termwise dilation argument.

## The variational limit

**Proposition 8.2 and Corollary 1.2.** For every nonnegative square matrix $X$ let $b$ be its variational Bethe permanent, with value zero if no doubly stochastic matrix is supported on $X$. For every $n\ge1$,

$$
b^n\le P_n(X)\le (n+1)^{2k^2} b^n .
$$

Taking roots proves convergence to $b$ and identifies it with the infimum of **every** positive tail. These bounds use no comparison between degrees. The proof also gives a lower bound $b^n$ on the permanent of **each** permutation lift.

## Reading the proofs

| Result | Where to start |
| --- | --- |
| Original rational question by Navin K. | [Target by @caprest](lean/MatrixStatement.lean) and [verified_MO198423](lean/ApplyDouble.lean) |
| Independent theorem in the stated ranges | [Independent](lean/Independent.lean) combines the two sides of the split with [order three](lean/OrderThree.lean), [order four and the general threshold](lean/HighRange.lean). |
| Real stability | [ForestLaw](lean/ForestLaw.lean) attaches groups. [Reserve](lean/Reserve.lean) keeps one constraint. [SelectForest](lean/SelectForest.lean) controls the remaining cost. |
| Order-four computation | [Table 1](lean/GridPrecision.lean) and [Table 2](lean/TableCounts.lean), [rounded row bounds](lean/ScoreWitness.lean) and [exact minima](lean/OrderFourCases.lean) |
| Cover formula and limit | [LiftAverage](lean/LiftAverage.lean), [BetheMaximum](lean/BetheMaximum.lean) and [DegreeLifts](lean/DegreeLifts.lean) |
| Product bound and one unrestricted row or column | [TiltProduct](lean/TiltProduct.lean), [TiltOne](lean/TiltOne.lean) and [TiltTranspose](lean/TiltTranspose.lean) |
| All-order equality and gap | [CrossLoss](lean/CrossLoss.lean), [ApplyDouble](lean/ApplyDouble.lean) and [ExpectedLift](lean/ExpectedLift.lean) |

[The 100 compared statements](docs/theorem-map.md) retain the first 39 targets from version 1.2.0. Positions 40–42 now contain stronger results with the doubled-order hypothesis discharged. The three old implications are still proved. Another 1,062 public theorems are checked for axioms and included in the solution export for kernel replay. [Challenge](lean/Challenge.lean) is a separate statement file. Its 100 intentional placeholders do not occur in the proof graph. The [verification record](verification/README.md) gives the exact scope.

## Rebuilding

The [Lean project](lean/README.md) uses Lean 4.35.0 and the dependencies in its [lock file](lean/lake-manifest.json). All local proofs and finite data are included. With elan, Python 3.10 or later, Git and a C toolchain, run

```sh
python -B scripts/verify_all.py --quick
(cd lean && lake exe cache get && lake build)
python -B scripts/check_lean.py --jobs 2
```

The first command verifies the repository inventory, regenerates the manuscript archive and reruns the computations. The final command rebuilds all 130 modules in temporary storage, compares compiled statements and replays the solution in an empty kernel. See the [reproduction guide](docs/reproduction.md) for TeX, Linux and offline options.

Two independent Python programs check the 109 grid rows and 396 parameter pairs. Six pairs need an extra divisibility test and exact evaluation over 221 matrix orbits. Lean independently proves the bounds and the completeness of the enumeration. See the [primary results](computations/results/check_four.json), [independent results](computations/results/audit_four.json) and [calculation guide](computations/README.md).

Chen Yanxi used OpenAI Codex (`gpt-6.3-astra`) for research, programming, proof development and writing. The verification record is an author report. The [source credits](docs/contributions.md) identify prior results and public research notes.

## Citation and rights

Use [CITATION.cff](CITATION.cff) or [citation.bib](citation.bib). The [history](HISTORY.md) identifies earlier public notes.

Original software is licensed under [Apache-2.0](LICENSE). The manuscript, figures, TeX files and PDF are © 2026 Chen Yanxi. All rights reserved. See [NOTICE](NOTICE) for details.
