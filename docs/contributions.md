# Sources and contributions

Chen Yanxi is the author of the manuscript. OpenAI Codex, using model `gpt-6.3-astra`, provided extensive assistance with the mathematical arguments, literature checks, counterexample searches, verification programs, Lean development, writing and packaging. All local source and calculation checks reported here are reproducibility checks. They cannot establish proof priority or take the place of independent mathematical review.

## Prior proof and application

On 12 December 2026, [yukiiqwq245](https://github.com/yukiiqwq245/Math/tree/da72eb5945121186f9d72424a25da563e4517c8f/Conjecture28) published a Lean development including [HKV.coefficientwise](https://github.com/yukiiqwq245/Math/blob/da72eb5945121186f9d72424a25da563e4517c8f/Conjecture28/HKV28/Conjecture28.lean#L17-L20). That theorem already implies the non-strict inequality for all orders and margins. Its coefficient comparison is stronger than a product inequality for evaluations. The [separate translation](lean-bridge.md) proves the implication to the rational statement formalized by [@caprest](https://github.com/lefttosolve2/open-math-agents/pull/70889). The present paper offers a different method and gives equality criteria in the specified ranges. No priority claim is made for those criteria.

The author reported the earlier proof on the [Left to Solve board](https://lefttosolve.com/p/mo-198423/) in note 2846429 on 18 December 2026. A report of prior work is distinct from a proof submission and from the platform's verdict. The [degree-three subproblem](https://lefttosolve.com/p/mo-198423.R1.H2/) concerns support graphs of arbitrary order. The order-three calculation in the paper cannot settle that subproblem by itself.

## Other earlier work

- Navin K. posed the [constant-margin problem](https://mathoverflow.net/questions/198423) in 2015, noting the scaled permutations and the case of at most two nonzero entries per row.
- The lift interpretation and coefficient formulas are part of the Bethe permanent literature. [Huang, Kashyap and Vontobel](https://arxiv.org/abs/2306.02280v4) state the numerical comparison as Conjecture 28 in version 4, and establish the one-step case. In [version 2](https://arxiv.org/pdf/2306.02280v2#page=11) the conjecture was numbered 29. See also [Huang, Conjecture 65](https://arxiv.org/abs/2412.05942).
- [Straszak and Vishnoi](https://arxiv.org/abs/1708.02581) give a stability-based framework for binary graphical models. The [Left to Solve board](https://lefttosolve.com/p/mo-198423) includes the hypergeometric normalization in note 2653743 by `mariebks`. Note 2502968 by `yuka30240` uses the binary capacity contraction, citing note 2386522. The same discussion contains arguments for two selections, the balanced margin and estimates on high-girth supports, and the one-vertex comparison in note 2762309. The manuscript proves its required scalar estimate directly and does not rely on the correctness of the other board arguments.
- Convergence of the finite-cover values also follows by applying [Gurvits's permanent lower bound](https://arxiv.org/abs/1106.2844) to each lift and using [Vontobel's limsup identity](https://arxiv.org/abs/1107.4196v3). Section 8 explains this separate argument. Convergence by itself is not a priority claim of this paper.

## Scope of this work

The manuscript uses polarization to attach an entire group at a new vertex, keeps a constraint for the final step and estimates the cost of matching other groups position by position. A weighted forest argument gives the all-order cutoff. A comparison of interpolated binomial and Poisson masses reduces the infinite range in order four to explicit finite bounds.

[HISTORY.md](../HISTORY.md) lists the author's preliminary research notes. The [references](../paper/references.tex) give the source versions used. Software provenance and license boundaries are recorded in [NOTICE](../NOTICE).
