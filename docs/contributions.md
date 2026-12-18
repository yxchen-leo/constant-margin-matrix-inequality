# Sources and contributions

Chen Yanxi is the author of the manuscript. OpenAI Codex, using model `gpt-6.3-astra`, provided extensive assistance with the mathematical arguments, literature checks, counterexample searches, verification programs, Lean development, writing and packaging. All local source and calculation checks reported here are reproducibility checks. They cannot establish proof priority or take the place of independent mathematical review.

## Earlier work

- Navin K. posed the [constant-margin problem](https://mathoverflow.net/questions/198423) in 2015, noting the scaled permutations and the case of at most two nonzero entries per row.
- The lift interpretation and coefficient formulas are part of the Bethe permanent literature. [Huang, Kashyap and Vontobel](https://arxiv.org/abs/2306.02280v4) state the numerical comparison as Conjecture 28 in version 4, and establish the one-step case. In [version 2](https://arxiv.org/pdf/2306.02280v2#page=11) the conjecture was numbered 29. See also [Huang, Conjecture 65](https://arxiv.org/abs/2412.05942).
- [Straszak and Vishnoi](https://arxiv.org/abs/1708.02581) give a stability-based framework for binary graphical models. The [Left to Solve board](https://lefttosolve.com/p/mo-198423) includes the hypergeometric normalization in note 2653743 by `mariebks`. Note 2502968 by `yuka30240` uses the binary capacity contraction, citing note 2386522. The same discussion contains arguments for two selections, the balanced margin and estimates on high-girth supports, and the one-vertex comparison in note 2762309. The manuscript proves its required scalar estimate directly and does not rely on the correctness of the other board arguments.
- Convergence of the finite-cover values also follows by applying [Gurvits's permanent lower bound](https://arxiv.org/abs/1106.2844) to each lift and using [Vontobel's limsup identity](https://arxiv.org/abs/1107.4196v3). Section 8 explains this separate argument. Convergence by itself is not a priority claim of this paper.

## Scope of this work

The manuscript uses polarization to attach an entire group at a new vertex, keeps a constraint for the final step and estimates the cost of matching other groups position by position. A weighted forest argument gives the all-order cutoff. A comparison of interpolated binomial and Poisson masses makes the infinite range in order four finite after an analytic reduction.

[HISTORY.md](../HISTORY.md) lists the author's preliminary research notes. The [references](../paper/references.tex) give the source versions used. Software provenance and license boundaries are recorded in [NOTICE](../NOTICE).
