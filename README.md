# A coefficient inequality for finite-cover Bethe permanents

**Chen Yanxi** · Version 1.3.0-rc1 · 22 pages · 29 December 2026

[Paper (PDF)](output/pdf/ConstantMarginInequality.pdf) · [TeX](paper/main.tex) · [Reproduction](docs/reproduction.md) · [Theorem map](docs/theorem-map.md) · [Earlier proof](docs/lean-bridge.md) · [Attribution](docs/contributions.md) · [Releases](https://github.com/yxchen-leo/constant-margin-matrix-inequality/releases)

Let $P_n(X)$ be the expected permanent of a permutation lift of a square matrix $X$ of indeterminates. In a lift, each entry becomes a block equal to that entry times an independent uniform $n\times n$ permutation matrix. The question is how the coefficients change when the lift degree is split.

## The gap in all orders

**Theorem 1.3.** Fix an order $k\ge1$ and positive integers $u,v$. Put $N=u+v$ and $C=\binom Nu$. For a nonnegative integer matrix $B$ with all row and column sums $N$, let $Z$ be the ratio of the coefficient of $X^B$ in $P_uP_v$ to its coefficient in $P_N$. This is the normalized rational sum in [MathOverflow 198423](https://mathoverflow.net/questions/198423), with $M=u$. A scaled permutation matrix has $Z=1$. For every other $B$,

$$
 Z^2\ge 1+\frac{2}{C^{2k}}.
$$

Thus every coefficient of $P_uP_v-P_N$ is nonnegative. Among matrices with the specified margins it vanishes exactly at scaled permutations. For nonnegative numerical $X$, equality $P_u(X)P_v(X)=P_N(X)$ holds exactly when the support of $X$ admits at most one perfect matching.

The [earlier theorem by yukiiqwq245](https://github.com/yukiiqwq245/Math/blob/da72eb5945121186f9d72424a25da563e4517c8f/Conjecture28/HKV28/Conjecture28.lean#L17-L20) proves the non-strict coefficient comparison. To get the gap we switch one entry between two copies of $B$. Only pairs of splits that agree there survive. Section 10 bounds the lost weight, then uses the earlier theorem on the switched matrix of order $2k$. The [Lean 4.35.0 application](lean/ApplyDouble.lean) now checks that last step in the main build. The earlier result is proved from [pinned source](docs/lean-bridge.md) inside the same environment. The exported gap, equality and evaluation theorems have no doubled-order premise.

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

[Corollary 1.2](paper/sections/01-result.tex) also shows that for every nonnegative square matrix $X$, the sequence $P_n(X)^{1/n}$ converges to the Bethe permanent of $X$. Its limit is the infimum of every tail.

## Independent proof and verification

A row and a column independently sample labelled positions. Each matrix entry specifies a group at the two endpoints. A weighted match of the counts gives a tensor contraction for the normalized coefficient ratio. Contractions along a forest preserve real stability. Keeping a single edge or a whole row until the last step gives lower bounds on the remaining contraction.

| Scope | Evidence |
| --- | --- |
| Orders one through three | Analytic proof in Sections 2 to 5. Finite tests are supplemental. |
| Order four | Analytic reduction in Sections 4 and 6. The finite proof in Section 7 uses rational bounds and exact sums. |
| Higher orders | Explicit sufficient condition proved in Section 4. |
| [Unified Lean 4.35.0 build](lean/README.md) | 91 modules, 248 audited declarations and 42 independent statement comparisons. Includes the unrestricted gap, all equality cases, the expected lift formula and convergence to each positive-tail infimum. |
| [Stability and high margins](docs/theorem-map.md) | Both marginals in an attachment, signed shift and polarization, capacity, the stable binary contraction, and the two threshold implications with their inputs stated explicitly. |
| [Order-four calculations](lean/Grid.lean) | A kernel proof of (6.3) for every ordered nonpure grid row. [ExceptionRows](lean/ExceptionRows.lean) checks the parameter range and the divisibility reduction given the two score bounds. |
| [Historical Lean 4.33.1 build](docs/lean-bridge.md) | Preserved as a separate reproduction of the prior application. |

## Rebuilding

Run `python -B scripts/prepare_hkv.py SOURCE` before `lake build` in `lean/`. From the repository root, `SOURCE` can be the [pinned ZIP](https://github.com/yukiiqwq245/Math/archive/da72eb5945121186f9d72424a25da563e4517c8f.zip) or its `Conjecture28` directory. The [reproduction guide](docs/reproduction.md) gives the complete commands. The repository and the ancillary archive exclude the 46 external source files.

To rerun the finite part use Python 3.10 or later with its standard library and assertions enabled.

```sh
python -B scripts/verify_release.py
python -B scripts/verify_all.py --proof-only
```

Two independent implementations check the same 109 grid rows and 396 parameter pairs. Six pairs require an additional divisibility test and exact evaluation over 221 matrix orbits. See the [primary results](computations/results/check_four.json), [independent results](computations/results/audit_four.json) and [calculation guide](computations/README.md).

The [verification record](verification/README.md) distinguishes the unrestricted result from the independent proof in Sections 2–7. The latter is partially formalized. The full forest construction, reserved-edge and reserved-row probability estimates, the order-three argument, the Poisson reduction and the exceptional matrix enumeration remain outside Lean. The identification of the root limit with the ordinary variational Bethe permanent uses the literature cited in Section 8.

Chen Yanxi used OpenAI Codex for research, programming, proof work and writing. The previous editions record the model identifiers used for those revisions. This is an author verification record. It does not establish peer review or priority.

## Citation and rights

Use [CITATION.cff](CITATION.cff) or [citation.bib](citation.bib). The [history](HISTORY.md) identifies earlier public notes.

Original software is licensed under [Apache-2.0](LICENSE). The manuscript, figures, TeX files and PDF are © 2026 Chen Yanxi. All rights reserved. See [NOTICE](NOTICE) for details.
