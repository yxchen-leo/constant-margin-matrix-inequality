# Mathematical statements checked in Lean

The Lean development isolates 17 results used in the argument. Seven have a separate interface in [Challenge.lean](../lean/Challenge.lean). The table identifies the mathematical content of these seven. The other ten are supporting lemmas. [Audit.lean](../lean/Audit.lean) lists every declaration in the axiom check.

| Paper | Lean theorem | What the theorem uses and proves |
| --- | --- | --- |
| Lemma 2.2 | [MatchingSlot.contract](../lean/MatchingSlot.lean) | For nonnegative $A,B,C,D$ with $AD\le BC$ and complementary positive $p,q$, a scalar lower bound $Lx^py^q\le A+Bx+Cy+Dxy$ implies $L\le B/p+C/q$. Zero coefficients are allowed. |
| Lemma 4.1 | [ForestCharge.component](../lean/ForestCharge.lean) | Given bounds on the number of edges and the total mass of a component with $a$ rows and $b$ columns, the sum of $2x-x^2$ is at most $a+b-1$. |
| Equation (4.1) | [ForestCharge.residual](../lean/ForestCharge.lean) | For decreasing weights with a nonnegative final weight and a prefix inequality on selected edges, the residual weight is bounded by the weighted sum of $(1-x)^2$. |
| Equation (6.1) | [ForestCharge.four_rows](../lean/ForestCharge.lean) | Given each of the four inequalities with one omitted row, sum and rearrange them. |
| Section 6 | [ForestCharge.curvature](../lean/ForestCharge.lean) | The final quadratic estimate for the second derivative is positive when $r\le m$, $t>0$ and $\ell\le 7/10$. On paper $r=j+1$ and $\ell=\log 2$. |
| Equation (1.4) | [CoverMass.profile](../lean/CoverMass.lean) | Rational identity for one normalized summand. The index set is any finite type. The complementary entry bounds are hypotheses. Apply it to all pairs of matrix indices, then sum. |
| Corollary 1.2 | [TailLimit.log_limit](../lean/TailLimit.lean) | Given $L>0$, $h>0$, the lower bound $P_n\ge h^n$ for $n\ge L$ and submultiplicativity for both indices at least $L$, the sequence $\log(P_n)/n$ tends to its tail infimum. |

## Checking the boundary

The [shared definitions](../lean/CoverDefinitions.lean) define the rational factorial expressions. [Solution.lean](../lean/Solution.lean) imports the proof modules. The seven `sorry` terms are confined to the independent specification. Neither the solution nor its audit imports that specification. [CheckTypes.lean](../scripts/CheckTypes.lean) loads the two compiled environments separately and compares the level parameters and Lean expressions of the seven theorem types. This is a local type comparison, separate from kernel replay and from any external registry.

The proof closure has no placeholders. Each audited result uses at most `propext`, `Quot.sound` and `Classical.choice`. The [log](../verification/lean.log) records the module order, types compared and replay result.

The arguments establishing stability of polynomials, the graph construction of the greedy forest, the analytic comparisons involving interpolation and the gamma function, and the reduction to finite computations are in the paper. The two Python checks are outside the kernel. The Lean statement of the tail limit takes the upper and lower bounds as hypotheses. It does not formalize graph covers or identify the limit with the Bethe permanent. The matrix theorem as a whole is a paper proof with a finite computational part in order four.
