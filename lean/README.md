# Lean proofs for constant-margin matrices

Import [Solution](Solution.lean) for the 4.35.0 development. The main rational functions are in [CoverDefinitions](CoverDefinitions.lean). The namespace `Margin` includes the bounded encodings of the matrices, the factorial coefficient, the convolution and the finite real evaluation.

* [MatrixBridge](MatrixBridge.lean) proves equivalence to the coefficient statement for arbitrary order. [SmallOrders](SmallOrders.lean) proves the exact rational bounds in orders one and two.
* [Support](Support.lean) decomposes matrices into supported permutations and derives the equality test for numerical evaluation. [CoverLimit](CoverLimit.lean) treats convergence and tail infima, including vanishing sequences. The [theorem map](../docs/theorem-map.md) lists the hypotheses.
* [MatchingSlot](MatchingSlot.lean), [ForestCharge](ForestCharge.lean), [CoverMass](CoverMass.lean) and [TailLimit](TailLimit.lean) give scalar and analytic steps used in the paper.
* [TiltProduct](TiltProduct.lean) proves the sharp product lemma. [TiltOne](TiltOne.lean), [TiltTranspose](TiltTranspose.lean) and [TiltNumerical](TiltNumerical.lean) apply it to the support condition in Section 9. No earlier coefficient theorem is needed here.
* [CrossRange](CrossRange.lean) determines all possible counts at one entry. [CrossLoss](CrossLoss.lean) and [CrossDouble](CrossDouble.lean) quantify the loss when switching that entry. [CrossEquality](CrossEquality.lean) proves the gap and equality cases from a doubled-order comparison. [ApplyDouble](ApplyDouble.lean) supplies it within this build. [ExpectedLift](ExpectedLift.lean) identifies the lift expectation and proves the equality test and root limit.
* [Attachment](Attachment.lean) verifies the two marginals and capacity at their expected exponents. [StableSlots](StableSlots.lean) proves the binary contraction. [LargeMargin](LargeMargin.lean) proves the two analytic threshold implications. [Grid](Grid.lean) checks the real logarithmic grid inequality. [ExceptionRows](ExceptionRows.lean) treats the indivisibility argument given the tabulated row bounds.

Run `python scripts/prepare_hkv.py SOURCE` from the repository root before building. [Setup and source pins](../docs/lean-bridge.md) describe the ZIP and directory options. The project uses no compiled dependency on Lean 4.33.1.

[Challenge](Challenge.lean) imports Mathlib and states 42 comparison targets. Its deliberate placeholders remain outside the proof dependencies. [Audit](Audit.lean) covers all 42 results and 206 additional declarations. The [checker](../scripts/check_lean.py) also compares the types and referenced definitions and replays the proof export.

## Module order

The [machine-readable graph](audit.json) includes all 46 upstream modules. The table lists the local files in dependency order.

| Module | Direct imports |
| --- | --- |
| [Challenge](Challenge.lean) | `Mathlib.Data.Nat.Choose.Basic`, `Mathlib.Data.Rat.Cast.Order`, `Mathlib.Analysis.MeanInequalities`, `Mathlib.Analysis.Subadditive`, `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Data.Fintype.Pi`, `Mathlib.Data.Fintype.Prod`, `Mathlib.Data.Fintype.Sum`, `Mathlib.Algebra.BigOperators.Fin`, `Mathlib.Tactic.FinCases`, `Mathlib.Combinatorics.Hall.Basic`, `Mathlib.Topology.Order.LiminfLimsup`, `Mathlib.Analysis.SpecialFunctions.Pow.Real` |
| [MatchingSlot](MatchingSlot.lean) | `Mathlib.Analysis.MeanInequalities`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.LinearCombination`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.Ring` |
| [StableSlots](StableSlots.lean) | `MatchingSlot`, `HKV28.Rayleigh` |
| [Grid](Grid.lean) | `Mathlib.Analysis.Complex.ExponentialBounds`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Ring` |
| [ForestCharge](ForestCharge.lean) | `MatchingSlot`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.GCongr` |
| [LargeMargin](LargeMargin.lean) | `ForestCharge`, `Mathlib.Analysis.SpecialFunctions.Pow.Real`, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic` |
| [Attachment](Attachment.lean) | `MatchingSlot`, `HKV28.BooleanPolar` |
| [CoverDefinitions](CoverDefinitions.lean) | `Mathlib.Data.Nat.Choose.Basic`, `Mathlib.Data.Rat.Cast.Order`, `Mathlib.Analysis.MeanInequalities`, `Mathlib.Analysis.Subadditive`, `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Data.Fintype.Pi`, `Mathlib.Data.Fintype.Prod`, `Mathlib.Algebra.BigOperators.Fin`, `Mathlib.Tactic.FinCases`, `Mathlib.Combinatorics.Hall.Basic`, `Mathlib.Topology.Order.LiminfLimsup`, `Mathlib.Analysis.SpecialFunctions.Pow.Real` |
| [ExceptionRows](ExceptionRows.lean) | `CoverDefinitions`, `Mathlib.Tactic.Linarith` |
| [TiltKernel](TiltKernel.lean) | `Mathlib.Analysis.Convex.Deriv`, `Mathlib.Analysis.SpecialFunctions.Log.Deriv`, `Mathlib.Tactic.GCongr`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Positivity`, `Mathlib.Data.Nat.Choose.Basic` |
| [TiltBlock](TiltBlock.lean) | `TiltKernel` |
| [TiltWindow](TiltWindow.lean) | `TiltBlock` |
| [TiltPeak](TiltPeak.lean) | `TiltWindow` |
| [TiltPlane](TiltPlane.lean) | `TiltPeak` |
| [TiltProduct](TiltProduct.lean) | `TiltPlane` |
| [CoverMass](CoverMass.lean) | `CoverDefinitions`, `Mathlib.Data.Nat.Choose.Basic`, `Mathlib.Data.Rat.Cast.Order`, `Mathlib.Tactic.NormNum` |
| [MatrixBridge](MatrixBridge.lean) | `CoverMass` |
| [SmallOrders](SmallOrders.lean) | `MatrixBridge` |
| [Support](Support.lean) | `SmallOrders`, `Mathlib.Combinatorics.Hall.Basic` |
| [CrossSheets](CrossSheets.lean) | `Support`, `Mathlib.Data.Fintype.Sum`, `Mathlib.Data.Fintype.BigOperators` |
| [CrossBoundary](CrossBoundary.lean) | `CrossSheets` |
| [CrossPairs](CrossPairs.lean) | `CrossBoundary` |
| [CrossMass](CrossMass.lean) | `CrossPairs` |
| [TiltComplement](TiltComplement.lean) | `TiltProduct`, `CrossMass` |
| [TiltLayers](TiltLayers.lean) | `TiltComplement`, `Mathlib.Data.Finset.Powerset` |
| [TiltCount](TiltCount.lean) | `TiltLayers` |
| [CrossRange](CrossRange.lean) | `TiltCount` |
| [TiltRow](TiltRow.lean) | `TiltCount` |
| [TiltSparse](TiltSparse.lean) | `TiltRow`, `Mathlib.Tactic.IntervalCases` |
| [TiltPure](TiltPure.lean) | `TiltSparse` |
| [TiltOne](TiltOne.lean) | `TiltPure` |
| [CrossLoss](CrossLoss.lean) | `CrossRange`, `TiltOne` |
| [CrossDouble](CrossDouble.lean) | `CrossLoss` |
| [CrossEquality](CrossEquality.lean) | `CrossDouble` |
| [TailLimit](TailLimit.lean) | `Mathlib.Analysis.Subadditive`, `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Positivity` |
| [CoverLimit](CoverLimit.lean) | `Support`, `TailLimit`, `Mathlib.Topology.Order.LiminfLimsup`, `Mathlib.Analysis.SpecialFunctions.Pow.Real` |
| [TiltNumerical](TiltNumerical.lean) | `TiltOne`, `CoverLimit` |
| [MatrixStatement](MatrixStatement.lean) | `Mathlib.Data.Nat.Choose.Basic`, `Mathlib.Data.Rat.Cast.Order`, `Mathlib.Data.Fintype.Pi`, `Mathlib.Algebra.BigOperators.Group.Finset.Basic` |
| [HKVBridge](HKVBridge.lean) | `MatrixStatement`, `HKV28.Edge`, `Mathlib.Data.Rat.Cast.Order`, `Mathlib.Tactic.FieldSimp` |
| [HKVAnswer](HKVAnswer.lean) | `HKVBridge`, `HKV28.Conjecture28` |
| [ApplyDouble](ApplyDouble.lean) | `CrossEquality`, `TiltNumerical`, `HKVAnswer` |
| [ExpectedLift](ExpectedLift.lean) | `ApplyDouble` |
| [TiltTranspose](TiltTranspose.lean) | `TiltOne` |
| [Solution](Solution.lean) | `MatchingSlot`, `StableSlots`, `Grid`, `LargeMargin`, `Attachment`, `ExceptionRows`, `ExpectedLift`, `ForestCharge`, `CoverLimit`, `TailLimit`, `CrossEquality`, `TiltNumerical`, `TiltTranspose` |
| [Audit](Audit.lean) | `Solution` |

[Reproduction](../docs/reproduction.md) · [Comparison](comparator.json) · [Credits](UPSTREAM-NOTICE.txt)
