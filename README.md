# A coefficient inequality for finite-cover Bethe permanents

**Chen Yanxi** · Version 1.1.0 · 18 pages · 20 December 2026

[Paper (PDF)](output/pdf/ConstantMarginInequality.pdf) · [TeX](paper/main.tex) · [Reproduction](docs/reproduction.md) · [Theorem map](docs/theorem-map.md) · [Earlier proof](docs/lean-bridge.md) · [Attribution](docs/contributions.md) · [Releases](https://github.com/yxchen-leo/constant-margin-matrix-inequality/releases)

Let $P_n(X)$ be the expected permanent of a permutation lift of a square matrix $X$ of indeterminates. In a lift, each entry becomes a block equal to that entry times an independent uniform $n\times n$ permutation matrix. The question is how the coefficients change when the lift degree is split.

The [earlier proof by yukiiqwq245](https://github.com/yukiiqwq245/Math/blob/da72eb5945121186f9d72424a25da563e4517c8f/Conjecture28/HKV28/Conjecture28.lean#L17-L20) gives the coefficient inequality in **all orders**. Our [Lean translation](docs/lean-bridge.md) applies it to the exact rational sum in [MathOverflow 198423](https://mathoverflow.net/questions/198423). The paper develops another proof and determines equality in the following ranges.

**Theorem 1.1 and Corollary 8.1.** For matrices of order $1\le k\le4$ and all positive integers $u,v$, the polynomial

$$
P_u(X)P_v(X)-P_{u+v}(X)
$$

has nonnegative coefficients. Among exponent matrices $B$ with all row and column sums $u+v$, the coefficient vanishes exactly at $(u+v)$ times a permutation matrix. For a nonnegative numerical matrix $X$, equality $P_u(X)P_v(X)=P_{u+v}(X)$ holds exactly when the support of $X$ admits at most one perfect matching.

The coefficient bound implies the product comparison in [Huang, Kashyap and Vontobel, Conjecture 28, version 4](https://arxiv.org/pdf/2306.02280v4#page=11) when the denominator in that formulation is positive. The product form also covers zero permanents.

## Higher orders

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
| [Lean 4.35.0](lean/README.md) | 64 audited declarations, 30 independent comparisons. The conversion in (1.4), orders one and two, the support argument and the [specified limit results](docs/theorem-map.md) are checked here. |
| [Lean 4.33.1](docs/lean-bridge.md) | A separate application of the earlier theorem proves the full non-strict catalogue statement. |

To rerun the finite part use Python 3.10 or later with its standard library and assertions enabled.

```sh
python -B scripts/verify_release.py
python -B scripts/verify_all.py --proof-only
```

Two independent implementations check the same 109 grid rows and 396 parameter pairs. Six pairs require an additional divisibility test and exact evaluation over 221 matrix orbits. See the [primary results](computations/results/check_four.json), [independent results](computations/results/audit_four.json) and [calculation guide](computations/README.md).

The [verification record](verification/README.md) separates the two Lean environments. The independent argument in the paper is partially formalized. There is no claim of independent peer review, full formal verification or a priority ruling. Chen Yanxi used OpenAI Codex (model `gpt-6.3-astra`) in research, programming, proof work and writing.

## Citation and rights

Use [CITATION.cff](CITATION.cff) or [citation.bib](citation.bib). The [history](HISTORY.md) identifies earlier public notes.

Original software is licensed under [Apache-2.0](LICENSE). The manuscript, figures, TeX files and PDF are © 2026 Chen Yanxi. All rights reserved. See [NOTICE](NOTICE) for details.
