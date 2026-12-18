# A coefficient inequality for finite-cover Bethe permanents

**Chen Yanxi** · Repository v1.0.1 · 14 pages · 18 December 2026

[Paper (PDF)](output/pdf/ConstantMarginInequality.pdf) · [TeX](paper/main.tex) · [Reproduction](docs/reproduction.md) · [Lean coverage](docs/lean-bridge.md) · [Attribution](docs/contributions.md) · [Releases](https://github.com/yxchen-leo/constant-margin-matrix-inequality/releases)

Let $P_n(X)$ be the expected permanent of a permutation lift of a square matrix $X$ of indeterminates. In a lift, each entry becomes a block equal to that entry times an independent uniform $n\times n$ permutation matrix. The question is how the coefficients change when the lift degree is split.

**Theorem 1.1.** For matrices of order $1\le k\le4$ and all positive integers $u,v$, the polynomial

$$
P_u(X)P_v(X)-P_{u+v}(X)
$$

has nonnegative coefficients. Among exponent matrices $B$ with all row and column sums $u+v$, the coefficient vanishes exactly at $(u+v)$ times a permutation matrix. For a nonnegative numerical matrix $X$, equality $P_u(X)P_v(X)=P_{u+v}(X)$ holds exactly when the support of $X$ admits at most one perfect matching.

The coefficient inequality is equivalent to the constant-margin sum in [MathOverflow 198423](https://mathoverflow.net/questions/198423). It implies the numerical inequality in [Huang, Kashyap and Vontobel, Conjecture 28, version 4](https://arxiv.org/pdf/2306.02280v4#page=11) in these ranges. **The unrestricted problem in higher orders remains open here.**

## Higher orders

For $k\ge5$, let $3\le D\le k$ bound the number of positive entries in each row of the exponent matrix $B$. The coefficient is nonnegative with the same equality criterion whenever

$$
\min(u,v)\ge\max\left\lbrace 3,\frac{k}{2},\frac{k^2}{\pi(k-1)}
\left(\frac{D}{D-1}\right)^{(k-1)(D-1)^2/D}\right\rbrace.
$$

For a bound on all coefficients take $D=k$. For the numerical inequality and its equality criterion, use a bound $D$ on the number of positive entries per row of $X$. For example, the cutoff is 35 at order five, falling to 18 for exponent matrices with at most three positive entries per row. The paper also proves a forest criterion and gives an exact obstruction to a proposed termwise dilation argument.

[Corollary 1.2](paper/sections/01-result.tex) also shows that for every nonnegative square matrix $X$, the sequence $P_n(X)^{1/n}$ converges to the Bethe permanent of $X$. Its limit is the infimum of every tail.

## Proof and verification

A row and a column independently sample labelled positions. Each matrix entry specifies a group at the two endpoints. A weighted match of the counts gives a tensor contraction for the normalized coefficient ratio. Contractions along a forest preserve real stability. Keeping a single edge or a whole row until the last step gives lower bounds on the remaining contraction.

| Scope | Evidence |
| --- | --- |
| Orders one through three | Analytic proof in Sections 2–5. Finite tests are supplemental. |
| Order four | Analytic reduction in Sections 4 and 6. The finite proof in Section 7 uses rational bounds and exact sums. |
| Higher orders | Explicit sufficient condition proved in Section 4. |
| Lean | 17 audited declarations and 7 compiled type comparisons. The [scope table](docs/lean-bridge.md) identifies the hypotheses and the steps handled on paper. |

To rerun the finite part use Python 3.10 or later with its standard library and assertions enabled.

```sh
python -B scripts/verify_release.py
python -B scripts/verify_all.py --proof-only
```

Two independent implementations check the same 109 grid rows and 396 parameter pairs. Six pairs require an additional divisibility test and exact evaluation over 221 matrix orbits. See the [primary results](computations/results/check_four.json), [independent results](computations/results/audit_four.json) and [verification record](verification/README.md).

This is a computer-assisted research manuscript with partial Lean verification. There is no claim of independent peer review, full formal verification or a priority ruling. Chen Yanxi used OpenAI Codex (model `gpt-6.3-astra`) in research, programming, proof work and writing.

## Citation and rights

Use [CITATION.cff](CITATION.cff) or [citation.bib](citation.bib). The [history](HISTORY.md) identifies earlier public notes.

Original software is licensed under [Apache-2.0](LICENSE). The manuscript, figures, TeX files and PDF are © 2026 Chen Yanxi. All rights reserved. See [NOTICE](NOTICE) for details.
