# Lean proofs for constant-margin matrices

Use [Solution](Solution.lean) to import the proofs. The project builds with Lean 4.35.0 and the revisions in [lake-manifest.json](lake-manifest.json). It has no other proof dependency. A catalogue statement, the comparison statements and the solutions have separate roles.

* [MatrixStatement](MatrixStatement.lean) gives the original rational problem formalized by @caprest. [ApplyDouble](ApplyDouble.lean) proves `verified_MO198423` with its positive-order quantifier, all interior split margins and the signed exponent.
* [Challenge](Challenge.lean) imports only Mathlib. Its 100 statements use independent definitions with explicit bodies and 100 deliberate placeholders. They are compiled separately from [Solution](Solution.lean). Importing both into the same environment would introduce duplicate names.
* [Audit](Audit.lean) reports the axioms of every named public theorem. The 100 targets in [comparator.json](comparator.json) and the 1,062 additional declarations in [audit.json](audit.json) are also exported with dependencies for kernel replay.

## Which route proves which result

| Entry point | What it proves |
| --- | --- |
| [MatrixBridge](MatrixBridge.lean) | Positivity of denominators, complementation, the coefficient identity and the evaluation formula |
| [Independent](Independent.lean) | Theorem 1.1 and Corollary 8.1 through order four and under the explicit threshold in larger orders, including the equality criteria |
| [HighRange](HighRange.lean) | The two threshold cases, six example cutoffs and the combination of all margins at order four |
| [OrderThree](OrderThree.lean) | Strictness for nonpermutation tables of order three after reflection |
| [OrderFourCases](OrderFourCases.lean) | Reduction of the remaining order-four cases, including proof of the six strict minima |
| [GridPrecision](GridPrecision.lean), [ScoreWitness](ScoreWitness.lean), [TableCounts](TableCounts.lean) | Rounded bounds and counts in Tables 1 and 2 |
| [LiftAverage](LiftAverage.lean), [BetheMaximum](BetheMaximum.lean), [DegreeLifts](DegreeLifts.lean) | Expectation of a permutation lift, variational estimates, exact limit and infimum of every positive tail |
| [Dilations](Dilations.lean), [DoubledCycle](DoubledCycle.lean) | The conditional doubling implication and an obstruction to its grouped-summand version |
| [TiltOne](TiltOne.lean), [TiltTranspose](TiltTranspose.lean) | Support with at most one unrestricted row or column and at most two positive entries in each of the others |
| [CrossDouble](CrossDouble.lean), [CrossEquality](CrossEquality.lean) | Loss from a single switched entry and implications of a comparison in twice the order |
| [AllMargins](AllMargins.lean) | The weak inequality for all orders by the finite-cover proof following yukiiqwq245 |
| [ApplyDouble](ApplyDouble.lean), [ExpectedLift](ExpectedLift.lean) | Theorem 1.3 and the unrestricted product and equality statements, with the doubled-order input proved |

The [theorem map](../docs/theorem-map.md) gives links to individual statements and proofs. The [source guide](../docs/lean-bridge.md) explains the relation to the earlier argument.

## Rebuild

From this directory run

```sh
lake exe cache get
lake build
cd ..
python -B scripts/check_lean.py --jobs 2
```

The final command uses fresh storage for every project object. It verifies the imports, compares the compiled types and checks the exported dependencies with Lean's default kernel. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. No proof imports the statement file. The data generators in [computations](../computations/README.md) are optional when building Lean.

## Local imports in dependency order

The list below omits imports from Mathlib. An empty list means that the module has no local prerequisite. The parts through [Independent](Independent.lean) and the direct limit proof share elementary stability tools with the appendix. Neither one imports the general comparison.

| Module | Local imports |
| --- | --- |
| [Challenge](Challenge.lean) | — |
| [MatchingSlot](MatchingSlot.lean) | — |
| [SlotPolar](SlotPolar.lean) | `MatchingSlot` |
| [GroupChoose](GroupChoose.lean) | `SlotPolar` |
| [GroupPolar](GroupPolar.lean) | `GroupChoose` |
| [Attachment](Attachment.lean) | `MatchingSlot`, `GroupPolar` |
| [SlotLimits](SlotLimits.lean) | `SlotPolar` |
| [StableSlots](StableSlots.lean) | `MatchingSlot`, `SlotLimits` |
| [GroupBounds](GroupBounds.lean) | `StableSlots` |
| [VertexLaw](VertexLaw.lean) | `Attachment`, `GroupBounds` |
| [LeafStep](LeafStep.lean) | `VertexLaw` |
| [ForestLaw](ForestLaw.lean) | `LeafStep` |
| [SplitGroups](SplitGroups.lean) | `ForestLaw` |
| [TiltKernel](TiltKernel.lean) | — |
| [TiltBlock](TiltBlock.lean) | `TiltKernel` |
| [TiltWindow](TiltWindow.lean) | `TiltBlock` |
| [TiltPeak](TiltPeak.lean) | `TiltWindow` |
| [TiltPlane](TiltPlane.lean) | `TiltPeak` |
| [TiltProduct](TiltProduct.lean) | `TiltPlane` |
| [CoverDefinitions](CoverDefinitions.lean) | — |
| [CoverMass](CoverMass.lean) | `CoverDefinitions` |
| [MatrixBridge](MatrixBridge.lean) | `CoverMass` |
| [SmallOrders](SmallOrders.lean) | `MatrixBridge` |
| [Support](Support.lean) | `SmallOrders` |
| [CrossSheets](CrossSheets.lean) | `Support` |
| [CrossBoundary](CrossBoundary.lean) | `CrossSheets` |
| [CrossPairs](CrossPairs.lean) | `CrossBoundary` |
| [CrossMass](CrossMass.lean) | `CrossPairs` |
| [TiltComplement](TiltComplement.lean) | `TiltProduct`, `CrossMass` |
| [TiltLayers](TiltLayers.lean) | `TiltComplement` |
| [TiltCount](TiltCount.lean) | `TiltLayers` |
| [CrossRange](CrossRange.lean) | `TiltCount` |
| [TiltRow](TiltRow.lean) | `TiltCount` |
| [TiltSparse](TiltSparse.lean) | `TiltRow` |
| [TiltPure](TiltPure.lean) | `TiltSparse` |
| [TiltOne](TiltOne.lean) | `TiltPure` |
| [CrossLoss](CrossLoss.lean) | `CrossRange`, `TiltOne` |
| [CrossDouble](CrossDouble.lean) | `CrossLoss` |
| [SquareLaw](SquareLaw.lean) | `SplitGroups`, `CrossDouble` |
| [TiltLaw](TiltLaw.lean) | `SquareLaw` |
| [Reserve](Reserve.lean) | `TiltLaw` |
| [SparseEdges](SparseEdges.lean) | `ForestLaw` |
| [FractionalForest](FractionalForest.lean) | `SparseEdges` |
| [ForestCharge](ForestCharge.lean) | `MatchingSlot` |
| [LargeMargin](LargeMargin.lean) | `ForestCharge` |
| [Interpolation](Interpolation.lean) | `TiltLaw` |
| [StirlingTerms](StirlingTerms.lean) | — |
| [StirlingScale](StirlingScale.lean) | `StirlingTerms` |
| [ContinuousMass](ContinuousMass.lean) | `Interpolation`, `StirlingScale` |
| [PoissonBend](PoissonBend.lean) | `ContinuousMass` |
| [Grid](Grid.lean) | — |
| [PoissonCost](PoissonCost.lean) | `PoissonBend`, `Grid`, `ForestCharge` |
| [RowCurve](RowCurve.lean) | `PoissonCost` |
| [SimplexRows](SimplexRows.lean) | `RowCurve` |
| [RowScore](RowScore.lean) | `SimplexRows` |
| [SelectForest](SelectForest.lean) | `Reserve`, `FractionalForest`, `LargeMargin`, `RowScore` |
| [CycleSix](CycleSix.lean) | `SelectForest` |
| [CrossEquality](CrossEquality.lean) | `CrossDouble` |
| [HyperAtoms](HyperAtoms.lean) | `Interpolation` |
| [AdjacentPeak](AdjacentPeak.lean) | `HyperAtoms` |
| [ThreeChoice](ThreeChoice.lean) | `CycleSix`, `CrossEquality`, `AdjacentPeak` |
| [ThreePeaks](ThreePeaks.lean) | `ThreeChoice` |
| [FourOrbits](FourOrbits.lean) | `CrossEquality` |
| [LowerSums](LowerSums.lean) | `FourOrbits` |
| [SmallSide](SmallSide.lean) | `SelectForest`, `AdjacentPeak` |
| [OrderThree](OrderThree.lean) | `ThreePeaks`, `LowerSums`, `SmallSide` |
| [DyadicLogs](DyadicLogs.lean) | — |
| [AffineRows](AffineRows.lean) | `DyadicLogs` |
| [ExceptionRows](ExceptionRows.lean) | `CoverDefinitions` |
| [FiniteWeights](FiniteWeights.lean) | `AffineRows`, `RowScore`, `ExceptionRows` |
| [OrbitLayers](OrbitLayers.lean) | `FourOrbits` |
| [OrbitSplits](OrbitSplits.lean) | `OrbitLayers`, `LowerSums` |
| [UpperSums](UpperSums.lean) | `LowerSums` |
| [OrderFourCases](OrderFourCases.lean) | `FiniteWeights`, `OrbitSplits`, `UpperSums` |
| [HighRange](HighRange.lean) | `OrderFourCases`, `SmallSide` |
| [TailLimit](TailLimit.lean) | — |
| [CoverLimit](CoverLimit.lean) | `Support`, `TailLimit` |
| [Independent](Independent.lean) | `OrderThree`, `HighRange`, `CoverLimit` |
| [Dilations](Dilations.lean) | `Independent` |
| [DoubledCycle](DoubledCycle.lean) | `LowerSums` |
| [TiltNumerical](TiltNumerical.lean) | `TiltOne`, `CoverLimit` |
| [Channel](Channel.lean) | `GroupBounds` |
| [PortIdentity](PortIdentity.lean) | `Channel` |
| [ChannelAction](ChannelAction.lean) | `PortIdentity` |
| [Panels](Panels.lean) | `ChannelAction` |
| [Influence](Influence.lean) | `Panels` |
| [ShellBound](ShellBound.lean) | `Influence` |
| [PortSum](PortSum.lean) | `Channel` |
| [PortMinors](PortMinors.lean) | `PortSum` |
| [ExchangeSign](ExchangeSign.lean) | `PortMinors` |
| [Covers](Covers.lean) | `ShellBound`, `ExchangeSign` |
| [Patches](Patches.lean) | `Covers` |
| [Tracks](Tracks.lean) | `Patches` |
| [SheetRadius](SheetRadius.lean) | `Tracks` |
| [Defects](Defects.lean) | `SheetRadius` |
| [SparseSwitch](SparseSwitch.lean) | `Defects` |
| [BreakingLoops](BreakingLoops.lean) | `SparseSwitch` |
| [SparsePacking](SparsePacking.lean) | `BreakingLoops` |
| [UpperCover](UpperCover.lean) | `SparsePacking` |
| [SheetSwitch](SheetSwitch.lean) | `UpperCover` |
| [CoverWeights](CoverWeights.lean) | `SheetSwitch` |
| [PartitionCount](PartitionCount.lean) | `CoverDefinitions` |
| [CentralType](CentralType.lean) | `PartitionCount` |
| [PortAverage](PortAverage.lean) | `CoverWeights`, `CentralType` |
| [GroupedLower](GroupedLower.lean) | `PortAverage` |
| [QuotaRate](QuotaRate.lean) | `GroupedLower`, `SquareLaw` |
| [QuotaWords](QuotaWords.lean) | `QuotaRate` |
| [QuotaTrim](QuotaTrim.lean) | `QuotaWords` |
| [LiveStates](LiveStates.lean) | `QuotaTrim` |
| [CountRange](CountRange.lean) | `LiveStates` |
| [AllMargins](AllMargins.lean) | `CountRange` |
| [MatrixStatement](MatrixStatement.lean) | — |
| [ApplyDouble](ApplyDouble.lean) | `CrossEquality`, `TiltNumerical`, `AllMargins`, `MatrixStatement` |
| [CountProfiles](CountProfiles.lean) | `PartitionCount`, `CrossSheets` |
| [BetheSample](BetheSample.lean) | `CountProfiles`, `SplitGroups` |
| [BetheGroups](BetheGroups.lean) | `BetheSample` |
| [BetheLower](BetheLower.lean) | `BetheGroups` |
| [BinomialCentre](BinomialCentre.lean) | `BetheLower` |
| [BetheMaximum](BetheMaximum.lean) | `BinomialCentre`, `CoverLimit` |
| [LiftAverage](LiftAverage.lean) | `CountProfiles` |
| [DegreeLifts](DegreeLifts.lean) | `BetheMaximum`, `LiftAverage`, `Independent` |
| [ExpectedLift](ExpectedLift.lean) | `ApplyDouble`, `DegreeLifts` |
| [GridPrecision](GridPrecision.lean) | `DyadicLogs`, `Grid` |
| [ScoreWitness](ScoreWitness.lean) | `FiniteWeights` |
| [OrbitSizes](OrbitSizes.lean) | `LowerSums` |
| [CanonicalTables](CanonicalTables.lean) | `OrbitSizes` |
| [TableCounts](TableCounts.lean) | `CanonicalTables`, `OrbitLayers` |
| [TiltTranspose](TiltTranspose.lean) | `TiltOne` |
| [Solution](Solution.lean) | `Dilations`, `DoubledCycle`, `ExpectedLift`, `GridPrecision`, `ScoreWitness`, `TableCounts`, `TiltTranspose` |
| [Audit](Audit.lean) | `Solution` |

[Credits](UPSTREAM-NOTICE.txt) · [Software license](../LICENSE) · [Attribution](../docs/contributions.md)
