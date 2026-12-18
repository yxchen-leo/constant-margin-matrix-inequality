# Verification record

Repository release v1.0.1 updates the documentation. The logs cover the unchanged manuscript, computations and Lean sources from v1.0.0.

| Artifact | Scope |
| --- | --- |
| [manifest.json](manifest.json) | Versions, digests, counts, completion times and formal coverage |
| [computations.log](computations.log) | Output of the five-program comparison run |
| [lean.log](lean.log) | Compiler, dependency revisions checked, axioms, type comparisons and fresh replay |
| [paper.log](paper.log) | PDF build, TeX archive and inspection |
| [SHA256SUMS](SHA256SUMS) | SHA-256 of every tracked file other than the list itself |

The two Section 7 implementations use distinct logarithm bounds and matrix enumerators. The first maximizes over rows by dynamic programming. The second checks each sorted row and recomputes the normalized sum from factorial coefficients. Agreement concerns the exceptional parameter pairs, their divisibility reductions and orbit data. The analytic reduction to these checks is in the manuscript.

The [formalization map](../formalization.yaml) covers selected statements. See [Lean coverage](../docs/lean-bridge.md) for assumptions, including the distinction between independent specification placeholders and the proof dependency graph. See the [instructions](../docs/reproduction.md) to repeat each check.

These local records were generated in the course of the research. No third-party certification is asserted.
