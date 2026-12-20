# The finite proof in Section 7

Run these commands from the repository root with Python 3.10 or later and
assertions enabled. The five programs require only the standard library.

~~~sh
python -B scripts/check_computations.py --proof-only
python -B scripts/check_computations.py
~~~

The first command runs the two independent calculations for order four.
The second also runs three groups of supplementary tests. The driver reads
each program's JSON output, compares it with the corresponding file in
[results](results) and compares the exceptional cases across programs.
Changing the expected JSON cannot bypass the checks on the numbers of
cases or the agreement of the two methods.

| File in `computations` | Method |
| --- | --- |
| [check_four.py](../computations/check_four.py) | Bounds logarithms by a rational series with a rigorous tail estimate. Maximizes row scores by dynamic programming. Enumerates regular matrices by rows, groups them by row and column permutations and clears row denominators. |
| [audit_four.py](../computations/audit_four.py) | Uses a different logarithm series, enumerates sorted rows, forms sums of permutation matrices and evaluates factorial weights directly. Imports no other proof program. |
| [check_three.py](../computations/check_three.py) | Tests single-edge bounds through margin 80 and the graph argument through margin 15. Also computes selected sums exactly. The paper argument for order three is independent of these tests. |
| [check_forest.py](../computations/check_forest.py) | Cross-checks coefficient ratios and matchings for small orders, with additional cases of constraints incident to a common vertex. |
| [check_recursions.py](../computations/check_recursions.py) | Checks the example in Section 8 and two auxiliary tests on distributions of ordered permutation decompositions. |

The audit lists 357,095 rows for 396 parameter pairs and checks a further
109 grid points. In six exceptional cases, the two methods agree on the
divisors, the numbers of matrices and orbits, and the least strict values.
They account for 64,768 labelled matrices in 221 orbits. These calculations
use exact arithmetic. Their application to the theorem depends on the
analytic reductions in the paper. The three supplementary tests give
examples and cross-checks. They do not supply any of those reductions.
