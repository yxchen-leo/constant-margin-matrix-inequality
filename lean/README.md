# Lean proofs for constant-margin matrices

Import [Solution](Solution.lean) for the 4.35.0 development. The main rational functions are in [CoverDefinitions](CoverDefinitions.lean). The namespace `Margin` includes the bounded encodings of the matrices, the factorial coefficient, the convolution and the finite real evaluation.

* [MatrixBridge](MatrixBridge.lean) proves equivalence to the coefficient statement for arbitrary order. [SmallOrders](SmallOrders.lean) proves the exact rational bounds in orders one and two.
* [Support](Support.lean) decomposes matrices into supported permutations and derives the equality test for numerical evaluation. [CoverLimit](CoverLimit.lean) treats convergence and tail infima, including vanishing sequences. The [theorem map](../docs/theorem-map.md) lists the hypotheses.
* [MatchingSlot](MatchingSlot.lean), [ForestCharge](ForestCharge.lean), [CoverMass](CoverMass.lean) and [TailLimit](TailLimit.lean) give scalar and analytic steps used in the paper.

[Challenge](Challenge.lean) imports Mathlib and states the 30 comparison targets independently. Its 30 deliberate placeholders are outside the proof dependencies. Keep it separate from Solution. [Audit](Audit.lean) checks the axioms of the 30 results and 34 additional declarations. The release checks also compare the types and definitions and replay the proof export.

## Module order

| Module | Direct imports |
| --- | --- |
| [Challenge](Challenge.lean) | `Mathlib.Data.Nat.Choose.Basic`, `Mathlib.Data.Rat.Cast.Order`, `Mathlib.Analysis.MeanInequalities`, `Mathlib.Analysis.Subadditive`, `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Data.Fintype.Pi`, `Mathlib.Data.Fintype.Prod`, `Mathlib.Algebra.BigOperators.Fin`, `Mathlib.Tactic.FinCases`, `Mathlib.Combinatorics.Hall.Basic`, `Mathlib.Topology.Order.LiminfLimsup`, `Mathlib.Analysis.SpecialFunctions.Pow.Real` |
| [CoverDefinitions](CoverDefinitions.lean) | `Mathlib.Data.Nat.Choose.Basic`, `Mathlib.Data.Rat.Cast.Order`, `Mathlib.Analysis.MeanInequalities`, `Mathlib.Analysis.Subadditive`, `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Data.Fintype.Pi`, `Mathlib.Data.Fintype.Prod`, `Mathlib.Algebra.BigOperators.Fin`, `Mathlib.Tactic.FinCases`, `Mathlib.Combinatorics.Hall.Basic`, `Mathlib.Topology.Order.LiminfLimsup`, `Mathlib.Analysis.SpecialFunctions.Pow.Real` |
| [TailLimit](TailLimit.lean) | `Mathlib.Analysis.Subadditive`, `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Positivity` |
| [MatchingSlot](MatchingSlot.lean) | `Mathlib.Analysis.MeanInequalities`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.LinearCombination`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.Ring` |
| [CoverMass](CoverMass.lean) | `CoverDefinitions`, `Mathlib.Data.Nat.Choose.Basic`, `Mathlib.Data.Rat.Cast.Order`, `Mathlib.Tactic.NormNum` |
| [ForestCharge](ForestCharge.lean) | `MatchingSlot`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.GCongr` |
| [MatrixBridge](MatrixBridge.lean) | `CoverMass` |
| [SmallOrders](SmallOrders.lean) | `MatrixBridge` |
| [Support](Support.lean) | `SmallOrders`, `Mathlib.Combinatorics.Hall.Basic` |
| [CoverLimit](CoverLimit.lean) | `Support`, `TailLimit`, `Mathlib.Topology.Order.LiminfLimsup`, `Mathlib.Analysis.SpecialFunctions.Pow.Real` |
| [Solution](Solution.lean) | `MatchingSlot`, `ForestCharge`, `CoverLimit`, `TailLimit` |
| [Audit](Audit.lean) | `Solution` |

The [earlier theorem and its application](../docs/lean-bridge.md) use a separate 4.33.1 environment. None of the modules here imports them.

[Reproduction](../docs/reproduction.md) · [Comparison file](comparator.json) · [Source credits](UPSTREAM-NOTICE.txt)
