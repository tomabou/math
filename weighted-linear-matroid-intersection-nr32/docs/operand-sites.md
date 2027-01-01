# Products and inversions in the compiler's dependencies

[Verification scope](../paper/audit.tex) · [Paper to Lean](paper-map.md) · [Trace bound](../WLMI/History/Polynomial.lean)

This is a source index for reviewing Section 11. The [Lean query](../scripts/OperandSites.lean) starts at [`Setup.prepared_sourced`](../WLMI/ThreadBits/PreparedSource.lean) and traverses the local WLMI constants in types and bodies. It looks for direct references to the five nonlinear instructions, the setup multiplication and the listed builders, including those inside the coefficient language.

The query visited 20,699 declarations. Of the 403 matches, 213 have source positions and appear below. The other matches, including generated proofs and auxiliary functions, are visible in the raw report.

The groups give the relevant mathematical arguments. The dependency query also counts references in types and proofs. It cannot determine which branch runs or supply the operand invariant for a particular loop iteration. [Section 12](../paper/audit.tex) explains how the proof bounds the operands of the executed instructions on every tape.

Run the following from the project root after building WLMI.

```sh
lake env lean scripts/OperandSites.lean
python3 scripts/operand_sites.py --check
```

## Setup and translation

The compiler has a uniform bound for its literals and multiplication operands. The translation of time limits uses the short pace factor. [Paper](../paper/weightbits.tex)

| Module | Direct references |
|---|---|
| `Generator.Basic.StageCells` | [`Setup.Translate.Local.lift`](../WLMI/Generator/Basic/StageCells.lean#L377), [`Setup.Warp.Loaded.cell`](../WLMI/Generator/Basic/StageCells.lean#L535), [`Setup.Warp.nodes`](../WLMI/Generator/Basic/StageCells.lean#L563) |
| `Generator.Basic.StageWarp` | [`Setup.Warp.cell_ok`](../WLMI/Generator/Basic/StageWarp.lean#L86) |
| `Generator.Linear.StageExpression` | [`Setup.scalarStep`](../WLMI/Generator/Linear/StageExpression.lean#L15) |
| `Generator.SetupStart` | [`Setup.Makes.mul`](../WLMI/Generator/SetupStart.lean#L240), [`Setup.Makes.mulLeft`](../WLMI/Generator/SetupStart.lean#L244), [`Setup.Start.step`](../WLMI/Generator/SetupStart.lean#L481), [`Setup.Start.step_safe`](../WLMI/Generator/SetupStart.lean#L539) |
| `WeightBits.SetupValues` | [`WeightBits.SetupBits.bounded_atom`](../WLMI/WeightBits/SetupValues.lean#L116) |

## Auxiliary field and sampling

Subset sums use the input denominator. Each power takes one further copy of a fixed base. The companion matrix and unit columns have bounded coefficients. [Paper](../paper/rational.tex)

| Module | Direct references |
|---|---|
| `Extension.GuideGates` | [`Uniform.injectCode`](../WLMI/Extension/GuideGates.lean#L447) |
| `Extension.OrbitCode` | [`Scalar.basisCode`](../WLMI/Extension/OrbitCode.lean#L304) |
| `Extension.RollTrial` | [`Uniform.adjustCode`](../WLMI/Extension/RollTrial.lean#L216) |
| `Extension.Separation` | [`Uniform.nudgeCode`](../WLMI/Extension/Separation.lean#L35) |

## Chart selection, lifting and checks

Each change starts with a retained chart and the trial's letters. The small inverse, the mixed panel and the support checks are local computations. After a failed guard the saved chart is still available. [Paper](../paper/heights.tex)

| Module | Direct references |
|---|---|
| `Algebra.WoodCode` | [`Wood.scaleCode`](../WLMI/Algebra/WoodCode.lean#L92) |
| `Height.GuardScan` | [`Height.Test.spotsCode`](../WLMI/Height/GuardScan.lean#L98) |
| `Pairs.Plane` | [`Flag.grossCode`](../WLMI/Pairs/Plane.lean#L260), [`Flag.formCode`](../WLMI/Pairs/Plane.lean#L398) |
| `Recursion.RepairFactors` | [`Recover.primeCode`](../WLMI/Recursion/RepairFactors.lean#L258), [`Recover.crossCode`](../WLMI/Recursion/RepairFactors.lean#L272), [`Recover.fieldsCode`](../WLMI/Recursion/RepairFactors.lean#L392) |
| `Recursion.SkinDense` | [`Skin.Split.paintCode`](../WLMI/Recursion/SkinDense.lean#L17) |

## Elimination, pivots and delayed representations

Use replacement minors for a pivot reciprocal, the original residual history for a quadrant, and affine updates for buffered corrections. Masked queries use bounded coefficients and partial dot products. [Paper](../paper/pivotbits.tex)

| Module | Direct references |
|---|---|
| `Algebra.Inverse` | [`Gauss.small`](../WLMI/Algebra/Inverse.lean#L133), [`Gauss.chosenCode`](../WLMI/Algebra/Inverse.lean#L438) |
| `Arrays.RibbonRangeCost` | [`Ribbon.sumCode`](../WLMI/Arrays/RibbonRangeCost.lean#L184) |
| `Blocking.PanelBasic` | [`Panel.mixCode`](../WLMI/Blocking/PanelBasic.lean#L368), [`Panel.divCode`](../WLMI/Blocking/PanelBasic.lean#L400) |
| `Delay.DelayNext` | [`Delay.coeffCode`](../WLMI/Delay/DelayNext.lean#L111), [`Delay.diagCode`](../WLMI/Delay/DelayNext.lean#L113), [`Delay.alphaCode`](../WLMI/Delay/DelayNext.lean#L122) |
| `Delay.DelayProbeCost` | [`Delay.slotRowCode`](../WLMI/Delay/DelayProbeCost.lean#L201) |
| `Delay.DelayVector` | [`Delay.dotCode`](../WLMI/Delay/DelayVector.lean#L300), [`Delay.rightVec`](../WLMI/Delay/DelayVector.lean#L310), [`Delay.leftVec`](../WLMI/Delay/DelayVector.lean#L318), [`Delay.entryL`](../WLMI/Delay/DelayVector.lean#L353) |

## Deterministic solver and dimension reductions

Use the original augmented table for both deterministic dictionaries, the residual history for masks, and the kernel of a raw prefix for tall inputs. [Paper](../paper/pivotbits.tex)

| Module | Direct references |
|---|---|
| `Fallback.Costs` | [`Model.Build.pivotEntry`](../WLMI/Fallback/Costs.lean#L59) |
| `Reduction.Layout` | [`Reduce.Elim.actCode`](../WLMI/Reduction/Layout.lean#L164), [`Reduce.Elim.liveCode`](../WLMI/Reduction/Layout.lean#L181) |

## Weights and auxiliary real computations

The real factors come from powers of two, integral ranks, digit prices, the forest width and its rate. The radius uses counted denominators. A lift multiplies a correction by a rank or by a scale. [Paper](../paper/weightbits.tex)

| Module | Direct references |
|---|---|
| `Blocking.ThinBegin` | [`Far.outputCode`](../WLMI/Blocking/ThinBegin.lean#L257), [`Far.giveCode`](../WLMI/Blocking/ThinBegin.lean#L270) |
| `Height.DropDense` | [`Height.Local.dReplyCode`](../WLMI/Height/DropDense.lean#L166) |
| `Pairs.BridgeCost` | [`Flag.fullZCode`](../WLMI/Pairs/BridgeCost.lean#L369) |
| `Pairs.Radix` | [`Flag.publishCode`](../WLMI/Pairs/Radix.lean#L38) |
| `Pairs.RepairCost` | [`Flag.finalCode`](../WLMI/Pairs/RepairCost.lean#L35), [`Flag.sendCode`](../WLMI/Pairs/RepairCost.lean#L84), [`Flag.offsetCode`](../WLMI/Pairs/RepairCost.lean#L417), [`Flag.touchCode`](../WLMI/Pairs/RepairCost.lean#L433) |
| `Pairs.SkinCall` | [`Skin.answerCode`](../WLMI/Pairs/SkinCall.lean#L346) |
| `Scaling.WarmPublish` | [`Copanel.outputCode`](../WLMI/Scaling/WarmPublish.lean#L129), [`Copanel.giveCode`](../WLMI/Scaling/WarmPublish.lean#L143), [`Copanel.feedCode`](../WLMI/Scaling/WarmPublish.lean#L152) |
| `Weights.ChainCost` | [`Flag.liftPriceCode`](../WLMI/Weights/ChainCost.lean#L411) |
| `Weights.ForestFit` | [`Ball.largeCode`](../WLMI/Weights/ForestFit.lean#L63), [`Ball.prepareCode`](../WLMI/Weights/ForestFit.lean#L69), [`Ball.treeCode`](../WLMI/Weights/ForestFit.lean#L78) |
| `Weights.Policy` | [`Flag.lowerCode`](../WLMI/Weights/Policy.lean#L9) |
| `Weights.Quantile` | [`Ball.radiusCode`](../WLMI/Weights/Quantile.lean#L376), [`Ball.rateCode`](../WLMI/Weights/Quantile.lean#L384) |
| `Weights.Signals` | [`Ball.decideCode`](../WLMI/Weights/Signals.lean#L71) |

## Coefficient construction and validation

Bound every slot assignment, including rejected candidates. Interpolation multiplies by node differences or their reciprocals. A tensor word uses fresh factors and a coloring test uses one miss probability per factor. The validator uses sums of products. [Paper](../paper/weightbits.tex)

| Module | Direct references |
|---|---|
| `Circuits.AuditMatrix` | [`Design.Auditor.NatG.mul`](../WLMI/Circuits/AuditMatrix.lean#L148), [`Design.Auditor.KG.mul`](../WLMI/Circuits/AuditMatrix.lean#L170), [`Design.Auditor.Seen.mul`](../WLMI/Circuits/AuditMatrix.lean#L472) |
| `Circuits.AuditValid` | [`Design.Auditor.position`](../WLMI/Circuits/AuditValid.lean#L149), [`Design.Auditor.checkEntry`](../WLMI/Circuits/AuditValid.lean#L159), [`Design.Auditor.geometry`](../WLMI/Circuits/AuditValid.lean#L252) |
| `Circuits.BandWord` | [`Design.Rep.pair`](../WLMI/Circuits/BandWord.lean#L391), [`Design.NatG.pow`](../WLMI/Circuits/BandWord.lean#L426), [`Design.KG.pow`](../WLMI/Circuits/BandWord.lean#L435), [`Design.Rep.word`](../WLMI/Circuits/BandWord.lean#L477) |
| `Circuits.DeckCopies` | [`Design.Entries.mul`](../WLMI/Circuits/DeckCopies.lean#L152), [`Design.Entries.kr`](../WLMI/Circuits/DeckCopies.lean#L158) |
| `Circuits.FamilyLaunch` | [`Design.scaled_entries`](../WLMI/Circuits/FamilyLaunch.lean#L48), [`Design.first_entries`](../WLMI/Circuits/FamilyLaunch.lean#L54), [`Design.Lattice.degreeX`](../WLMI/Circuits/FamilyLaunch.lean#L208), [`Design.Lattice.degreeY`](../WLMI/Circuits/FamilyLaunch.lean#L213), [`Design.Lattice.degreeZ`](../WLMI/Circuits/FamilyLaunch.lean#L220) |
| `Circuits.GenAggregate` | [`Design.RlG.prod`](../WLMI/Circuits/GenAggregate.lean#L54), [`Design.KG.prod`](../WLMI/Circuits/GenAggregate.lean#L94) |
| `Circuits.GenLoop` | [`Design.NatG.mul`](../WLMI/Circuits/GenLoop.lean#L184), [`Design.KG.inv`](../WLMI/Circuits/GenLoop.lean#L220), [`Design.KG.mul`](../WLMI/Circuits/GenLoop.lean#L225) |
| `Circuits.LocalChange` | [`Design.expand_local`](../WLMI/Circuits/LocalChange.lean#L40), [`Design.any_entry`](../WLMI/Circuits/LocalChange.lean#L83) |
| `Circuits.UniformStep` | [`Design.Drawn.rightCopy`](../WLMI/Circuits/UniformStep.lean#L40), [`Design.Drawn.leftCopy`](../WLMI/Circuits/UniformStep.lean#L50) |
| `ColorHeight.Miss` | [`ColorHeight.missExpr`](../WLMI/ColorHeight/Miss.lean#L14) |
| `ColorHeight.Small` | [`Design.RlG.mul`](../WLMI/ColorHeight/Small.lean#L65) |
| `NumberHeight.Basis` | [`NumberHeight.Basis.update`](../WLMI/NumberHeight/Basis.lean#L21) |
| `Tensors.ColorSweep` | [`Weave.Pack.gate_cost`](../WLMI/Tensors/ColorSweep.lean#L23), [`Weave.Pack.feed_cost`](../WLMI/Tensors/ColorSweep.lean#L28) |
| `Tensors.ProductInterface` | [`Weave.Ready.mul`](../WLMI/Tensors/ProductInterface.lean#L57), [`Weave.Ready.inv`](../WLMI/Tensors/ProductInterface.lean#L78), [`Weave.Ready.pow`](../WLMI/Tensors/ProductInterface.lean#L89), [`Weave.CommonProduct.mk`](../WLMI/Tensors/ProductInterface.lean#L155), [`Weave.CommonProduct.real_control`](../WLMI/Tensors/ProductInterface.lean#L162), [`Weave.CommonProduct.real_prefix`](../WLMI/Tensors/ProductInterface.lean#L168) |
| `Tensors.Telescoping` | [`Weave.Start.pay`](../WLMI/Tensors/Telescoping.lean#L192) |

## Product application

Use the coefficient pool for each linear stage and the two encoded inputs for the bilinear stage. An exact completed product can be bounded directly from its mathematical inputs. [Paper](../paper/pivotbits.tex)

| Module | Direct references |
|---|---|
| `Algebra.Padding` | [`MM.encode`](../WLMI/Algebra/Padding.lean#L218), [`MM.decode`](../WLMI/Algebra/Padding.lean#L237), [`MM.elementary`](../WLMI/Algebra/Padding.lean#L276) |
| `Products.ArrayDot` | [`Design.Power.dotStep`](../WLMI/Products/ArrayDot.lean#L32) |
| `Products.CollapseWays` | [`Design.Power.enclosedCode`](../WLMI/Products/CollapseWays.lean#L216), [`Design.Power.exposedCode`](../WLMI/Products/CollapseWays.lean#L225) |

## Indices and layout

Address computations use dimension bounds, fixed bases, counters and loop positions. The untruncated product is bounded before taking a cap. [Paper](../paper/weightbits.tex)

| Module | Direct references |
|---|---|
| `Arrays.Ranks` | [`Ranks.rowCode`](../WLMI/Arrays/Ranks.lean#L58), [`Ranks.columnCode`](../WLMI/Arrays/Ranks.lean#L69) |
| `Blocking.BandsDeck` | [`Bands.partsCode`](../WLMI/Blocking/BandsDeck.lean#L149) |
| `Products.AmplifiedMap` | [`Design.Power.powCode`](../WLMI/Products/AmplifiedMap.lean#L39), [`Design.Power.partCode`](../WLMI/Products/AmplifiedMap.lean#L58), [`Design.Power.withinCode`](../WLMI/Products/AmplifiedMap.lean#L123), [`Design.Power.dispatchCode`](../WLMI/Products/AmplifiedMap.lean#L205), [`Design.Power.stepCode`](../WLMI/Products/AmplifiedMap.lean#L358) |
| `Products.CollapseWays` | [`Design.Power.columnsCode`](../WLMI/Products/CollapseWays.lean#L297) |
| `Products.CoordLoops` | [`Design.Power.xCode`](../WLMI/Products/CoordLoops.lean#L47), [`Design.Power.yCode`](../WLMI/Products/CoordLoops.lean#L55), [`Design.Power.addressCode`](../WLMI/Products/CoordLoops.lean#L63) |
| `Products.IndexedCost` | [`Design.Power.mulC`](../WLMI/Products/IndexedCost.lean#L22) |
| `Products.PoweredCorrect` | [`Design.Power.loadCode`](../WLMI/Products/PoweredCorrect.lean#L112), [`Design.Power.undoCode`](../WLMI/Products/PoweredCorrect.lean#L169) |
| `Products.PriceScaling` | [`Design.Power.leftCode`](../WLMI/Products/PriceScaling.lean#L95), [`Design.Power.rightCode`](../WLMI/Products/PriceScaling.lean#L104) |
| `Reduction.TallRate` | [`Tall.pieceCode`](../WLMI/Reduction/TallRate.lean#L110) |
| `Scaling.LayerDigitCost` | [`Layer.offsetCode`](../WLMI/Scaling/LayerDigitCost.lean#L349) |

## Instruction definitions and proofs about instructions

These include generic constructors, interpreters, recursors and proofs of equivalence. Their presence in a dependency list does not identify an extra step of the run. [Paper](../paper/audit.tex)

| Module | Direct references |
|---|---|
| `BodyHeight.Factors` | [`BodyHeight.atom_events`](../WLMI/BodyHeight/Factors.lean#L15), [`BodyHeight.atom_result`](../WLMI/BodyHeight/Factors.lean#L18) |
| `BodyHeight.RealTrace` | [`BodyHeight.RealGuard`](../WLMI/BodyHeight/RealTrace.lean#L39) |
| `Circuits.Slots` | [`Design.Op.casesOn`](../WLMI/Circuits/Slots.lean#L35), [`Design.Op.rec`](../WLMI/Circuits/Slots.lean#L35), [`Design.Op`](../WLMI/Circuits/Slots.lean#L35), [`Design.Op.mul`](../WLMI/Circuits/Slots.lean#L40), [`Design.Op.times`](../WLMI/Circuits/Slots.lean#L51), [`Design.Op.recip`](../WLMI/Circuits/Slots.lean#L52), [`Design.Op.kmul`](../WLMI/Circuits/Slots.lean#L58), [`Design.Op.kinv`](../WLMI/Circuits/Slots.lean#L59), [`Design.Op.scalar`](../WLMI/Circuits/Slots.lean#L143), [`Design.Op.paired`](../WLMI/Circuits/Slots.lean#L181) |
| `ColorHeight.Factor` | [`ColorHeight.Certified.operation`](../WLMI/ColorHeight/Factor.lean#L49), [`ColorHeight.Multiplier.inv`](../WLMI/ColorHeight/Factor.lean#L71), [`ColorHeight.Certified.mul`](../WLMI/ColorHeight/Factor.lean#L79) |
| `ColorHeight.Miss` | [`ColorHeight.out_miss`](../WLMI/ColorHeight/Miss.lean#L18), [`ColorHeight.Multiplier.miss`](../WLMI/ColorHeight/Miss.lean#L31) |
| `ColorHeight.Plain` | [`ColorHeight.plainTree.checked`](../WLMI/ColorHeight/Plain.lean#L21) |
| `ColorHeight.Prefix` | [`ColorHeight.guard_mono`](../WLMI/ColorHeight/Prefix.lean#L16) |
| `ColorHeight.Raw` | [`ColorHeight.Plain`](../WLMI/ColorHeight/Raw.lean#L59), [`ColorHeight.Plain.guard`](../WLMI/ColorHeight/Raw.lean#L61) |
| `ColorHeight.Rules` | [`_private.WLMI.ColorHeight.Rules.0.WLMI.ColorHeight.basic_plain`](../WLMI/ColorHeight/Rules.lean#L36), [`ColorHeight.Certified.atom`](../WLMI/ColorHeight/Rules.lean#L43), [`ColorHeight.Certified.slot`](../WLMI/ColorHeight/Rules.lean#L48), [`ColorHeight.Certified.size`](../WLMI/ColorHeight/Rules.lean#L52), [`ColorHeight.Certified.alphabet`](../WLMI/ColorHeight/Rules.lean#L56), [`ColorHeight.Certified.seq`](../WLMI/ColorHeight/Rules.lean#L60), [`ColorHeight.Certified.read`](../WLMI/ColorHeight/Rules.lean#L77), [`ColorHeight.Certified.table`](../WLMI/ColorHeight/Rules.lean#L84), [`ColorHeight.Certified.loop`](../WLMI/ColorHeight/Rules.lean#L98) |
| `ColorHeight.Variation` | [`ColorHeight.varies_atom`](../WLMI/ColorHeight/Variation.lean#L74), [`ColorHeight.varies_slot`](../WLMI/ColorHeight/Variation.lean#L85) |
| `ColorHeight.Vary` | [`ColorHeight.varies_local`](../WLMI/ColorHeight/Vary.lean#L19), [`ColorHeight.varies`](../WLMI/ColorHeight/Vary.lean#L39) |
| `Extension.ThreadPair` | [`Twin.Atomic.ticks`](../WLMI/Extension/ThreadPair.lean#L15), [`Twin.Atomic.eval`](../WLMI/Extension/ThreadPair.lean#L29), [`Twin.Atomic.thread`](../WLMI/Extension/ThreadPair.lean#L254) |
| `Extension.ThreadTime` | [`Model.Param.unit`](../WLMI/Extension/ThreadTime.lean#L21), [`Model.Param.Spec.unit`](../WLMI/Extension/ThreadTime.lean#L93) |
| `Language.ColorCost` | [`Model.Build.rt`](../WLMI/Language/ColorCost.lean#L16), [`Model.Build.rd`](../WLMI/Language/ColorCost.lean#L18) |
| `Language.InterpretAtom` | [`Twin.ticks_exact`](../WLMI/Language/InterpretAtom.lean#L13) |
| `Language.Meter` | [`Model.Build.kmul`](../WLMI/Language/Meter.lean#L219), [`Model.Build.kdiv`](../WLMI/Language/Meter.lean#L221) |
| `Language.Model` | [`Model.Atom.casesOn`](../WLMI/Language/Model.lean#L16), [`Model.Atom.rec`](../WLMI/Language/Model.lean#L16), [`Model.Atom`](../WLMI/Language/Model.lean#L16), [`Model.Atom.nmul`](../WLMI/Language/Model.lean#L53), [`Model.Atom.kmul`](../WLMI/Language/Model.lean#L68), [`Model.Atom.kinv`](../WLMI/Language/Model.lean#L69), [`Model.Atom.rtimes`](../WLMI/Language/Model.lean#L75), [`Model.Atom.rinv`](../WLMI/Language/Model.lean#L76), [`Model.Atom.ticks_le`](../WLMI/Language/Model.lean#L153) |
| `Language.SetupOps` | [`Setup.Prim.casesOn`](../WLMI/Language/SetupOps.lean#L58), [`Setup.Prim.rec`](../WLMI/Language/SetupOps.lean#L58), [`Setup.Prim`](../WLMI/Language/SetupOps.lean#L58), [`Setup.Prim.mul`](../WLMI/Language/SetupOps.lean#L66) |
| `Language.SetupRun` | [`Setup.Gen.ticks_pos`](../WLMI/Language/SetupRun.lean#L57) |
| `Language.Skeleton` | [`Twin.Instruction.casesOn`](../WLMI/Language/Skeleton.lean#L9), [`Twin.Instruction.rec`](../WLMI/Language/Skeleton.lean#L9), [`Twin.Instruction`](../WLMI/Language/Skeleton.lean#L9), [`Twin.Instruction.nmul`](../WLMI/Language/Skeleton.lean#L44), [`Twin.Instruction.rtimes`](../WLMI/Language/Skeleton.lean#L55), [`Twin.Instruction.kmul`](../WLMI/Language/Skeleton.lean#L62), [`Twin.Instruction.kinv`](../WLMI/Language/Skeleton.lean#L63), [`Twin.Instruction.rinv`](../WLMI/Language/Skeleton.lean#L65), [`Twin.instruction`](../WLMI/Language/Skeleton.lean#L86), [`Twin.Atomic.same`](../WLMI/Language/Skeleton.lean#L160) |
| `Language.Toll` | [`Model.Atom.ticks_pos`](../WLMI/Language/Toll.lean#L108) |
| `Language.Twin` | [`Twin.Atomic.casesOn`](../WLMI/Language/Twin.lean#L13), [`Twin.Atomic.rec`](../WLMI/Language/Twin.lean#L13), [`Twin.Atomic.nmul`](../WLMI/Language/Twin.lean#L85), [`Twin.Atomic.rtimes`](../WLMI/Language/Twin.lean#L107), [`Twin.Atomic.kmul`](../WLMI/Language/Twin.lean#L121), [`Twin.Atomic.kinv`](../WLMI/Language/Twin.lean#L123), [`Twin.Atomic.rinv`](../WLMI/Language/Twin.lean#L127) |
| `NumberHeight.Basis` | [`NumberHeight.Basis.control`](../WLMI/NumberHeight/Basis.lean#L39) |
| `NumberHeight.Collect` | [`NumberHeight.Combiner.casesOn`](../WLMI/NumberHeight/Collect.lean#L16), [`NumberHeight.Combiner.rec`](../WLMI/NumberHeight/Collect.lean#L16), [`NumberHeight.Combiner.mul`](../WLMI/NumberHeight/Collect.lean#L18), [`NumberHeight.Combiner.kmul`](../WLMI/NumberHeight/Collect.lean#L20), [`NumberHeight.Combiner.basic`](../WLMI/NumberHeight/Collect.lean#L24), [`NumberHeight.Combiner.bound`](../WLMI/NumberHeight/Collect.lean#L26) |
| `NumberHeight.Costs` | [`ColorHeight.Moderate.miss`](../WLMI/NumberHeight/Costs.lean#L31) |
| `NumberHeight.Inspect` | [`NumberHeight.CheckOp.mono`](../WLMI/NumberHeight/Inspect.lean#L27) |
| `NumberHeight.Primitive` | [`NumberHeight.pay`](../WLMI/NumberHeight/Primitive.lean#L16), [`NumberHeight.atom_checked`](../WLMI/NumberHeight/Primitive.lean#L47) |
| `NumberHeight.Protection` | [`ColorHeight.Moderate.inv`](../WLMI/NumberHeight/Protection.lean#L66), [`ColorHeight.Controlled.mul`](../WLMI/NumberHeight/Protection.lean#L78) |
| `SetupHeight.ThreadMachine` | [`ThreadBits.Machine.mk`](../WLMI/SetupHeight/ThreadMachine.lean#L16) |
