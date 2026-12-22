# Lean proofs for constant-margin matrices

Import [Solution](Solution.lean) for the 4.35.0 development. The main rational functions are in [CoverDefinitions](CoverDefinitions.lean). The namespace `Margin` includes the bounded encodings of the matrices, the factorial coefficient, the convolution and the finite real evaluation.

* [MatrixBridge](MatrixBridge.lean) proves equivalence to the coefficient statement for arbitrary order. [SmallOrders](SmallOrders.lean) proves the exact rational bounds in orders one and two.
* [Support](Support.lean) decomposes matrices into supported permutations and derives the equality test for numerical evaluation. [CoverLimit](CoverLimit.lean) treats convergence and tail infima, including vanishing sequences. The [theorem map](../docs/theorem-map.md) lists the hypotheses.
* [MatchingSlot](MatchingSlot.lean), [ForestCharge](ForestCharge.lean), [CoverMass](CoverMass.lean) and [TailLimit](TailLimit.lean) give scalar and analytic steps used in the paper.
* [TiltProduct](TiltProduct.lean) proves the sharp product lemma. [TiltOne](TiltOne.lean), [TiltTranspose](TiltTranspose.lean) and [TiltNumerical](TiltNumerical.lean) apply it to the support condition in Section 9. No earlier coefficient theorem is needed here.
* [CrossRange](CrossRange.lean) determines all possible counts at one entry. [CrossLoss](CrossLoss.lean) and [CrossDouble](CrossDouble.lean) quantify the loss when switching that entry. [CrossEquality](CrossEquality.lean) proves the gap and equality cases from a doubled-order comparison. The [separate Lean 4.33.1 build](../docs/lean-bridge.md) supplies this input.

[Challenge](Challenge.lean) imports Mathlib and states 42 comparison targets. Its deliberate placeholders are outside the proof dependencies. [Audit](Audit.lean) checks those 42 results and 143 additional declarations. The checks compare the types and definitions and replay the proof export.

## Module order

| Module | Direct imports |
| --- | --- |
| [Challenge](Challenge.lean) | `Mathlib.Data.Nat.Choose.Basic`, `Mathlib.Data.Rat.Cast.Order`, `Mathlib.Analysis.MeanInequalities`, `Mathlib.Analysis.Subadditive`, `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Data.Fintype.Pi`, `Mathlib.Data.Fintype.Prod`, `Mathlib.Data.Fintype.Sum`, `Mathlib.Algebra.BigOperators.Fin`, `Mathlib.Tactic.FinCases`, `Mathlib.Combinatorics.Hall.Basic`, `Mathlib.Topology.Order.LiminfLimsup`, `Mathlib.Analysis.SpecialFunctions.Pow.Real` |
| [CoverDefinitions](CoverDefinitions.lean) | `Mathlib.Data.Nat.Choose.Basic`, `Mathlib.Data.Rat.Cast.Order`, `Mathlib.Analysis.MeanInequalities`, `Mathlib.Analysis.Subadditive`, `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Data.Fintype.Pi`, `Mathlib.Data.Fintype.Prod`, `Mathlib.Algebra.BigOperators.Fin`, `Mathlib.Tactic.FinCases`, `Mathlib.Combinatorics.Hall.Basic`, `Mathlib.Topology.Order.LiminfLimsup`, `Mathlib.Analysis.SpecialFunctions.Pow.Real` |
| [TailLimit](TailLimit.lean) | `Mathlib.Analysis.Subadditive`, `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Positivity` |
| [MatchingSlot](MatchingSlot.lean) | `Mathlib.Analysis.MeanInequalities`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.LinearCombination`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.Ring` |
| [CoverMass](CoverMass.lean) | `CoverDefinitions`, `Mathlib.Data.Nat.Choose.Basic`, `Mathlib.Data.Rat.Cast.Order`, `Mathlib.Tactic.NormNum` |
| [ForestCharge](ForestCharge.lean) | `MatchingSlot`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.GCongr` |
| [MatrixBridge](MatrixBridge.lean) | `CoverMass` |
| [SmallOrders](SmallOrders.lean) | `MatrixBridge` |
| [Support](Support.lean) | `SmallOrders`, `Mathlib.Combinatorics.Hall.Basic` |
| [CoverLimit](CoverLimit.lean) | `Support`, `TailLimit`, `Mathlib.Topology.Order.LiminfLimsup`, `Mathlib.Analysis.SpecialFunctions.Pow.Real` |
| [CrossSheets](CrossSheets.lean) | `Support`, `Mathlib.Data.Fintype.Sum`, `Mathlib.Data.Fintype.BigOperators` |
| [CrossBoundary](CrossBoundary.lean) | `CrossSheets` |
| [CrossPairs](CrossPairs.lean) | `CrossBoundary` |
| [CrossMass](CrossMass.lean) | `CrossPairs` |
| [TiltKernel](TiltKernel.lean) | `Mathlib.Analysis.Convex.Deriv`, `Mathlib.Analysis.SpecialFunctions.Log.Deriv`, `Mathlib.Tactic.GCongr`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Positivity`, `Mathlib.Data.Nat.Choose.Basic` |
| [TiltBlock](TiltBlock.lean) | `TiltKernel` |
| [TiltWindow](TiltWindow.lean) | `TiltBlock` |
| [TiltPeak](TiltPeak.lean) | `TiltWindow` |
| [TiltPlane](TiltPlane.lean) | `TiltPeak` |
| [TiltProduct](TiltProduct.lean) | `TiltPlane` |
| [TiltComplement](TiltComplement.lean) | `TiltProduct`, `CrossMass` |
| [TiltLayers](TiltLayers.lean) | `TiltComplement`, `Mathlib.Data.Finset.Powerset` |
| [TiltCount](TiltCount.lean) | `TiltLayers` |
| [TiltRow](TiltRow.lean) | `TiltCount` |
| [TiltSparse](TiltSparse.lean) | `TiltRow`, `Mathlib.Tactic.IntervalCases` |
| [TiltPure](TiltPure.lean) | `TiltSparse` |
| [TiltOne](TiltOne.lean) | `TiltPure` |
| [CrossRange](CrossRange.lean) | `TiltCount` |
| [CrossLoss](CrossLoss.lean) | `CrossRange`, `TiltOne` |
| [CrossDouble](CrossDouble.lean) | `CrossLoss` |
| [CrossEquality](CrossEquality.lean) | `CrossDouble` |
| [TiltNumerical](TiltNumerical.lean) | `TiltOne`, `CoverLimit` |
| [TiltTranspose](TiltTranspose.lean) | `TiltOne` |
| [Solution](Solution.lean) | `MatchingSlot`, `ForestCharge`, `CoverLimit`, `TailLimit`, `CrossEquality`, `TiltNumerical`, `TiltTranspose` |
| [Audit](Audit.lean) | `Solution` |

None of these modules imports the earlier external theorem. The separate 4.33.1 check compiles a subset of these sources again with older API names.

[Reproduction](../docs/reproduction.md) · [Comparison file](comparator.json) · [Source credits](UPSTREAM-NOTICE.txt)
