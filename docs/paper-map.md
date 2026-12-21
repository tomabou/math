# From the paper to the Lean declarations

[Paper](../paper/main.pdf) · [Theorem](../WLMI.lean) · [Expanded specification](../Audit.lean) · [Proof guide](technical-note.md) · [Reproduction](audit.md)

The first link in each row opens the TeX paragraph that cites the declaration. The second opens the corresponding source line in the Lean development. These are navigation aids for this revision. A paragraph can combine several formal results, and the use of a name does not mean that Lean has checked the surrounding prose.

For the main result, start with [the complete statement](../WLMI.lean) and [its expanded form](../Audit.lean), then read the [input](../WLMI/Spec.lean), [membership arrays](../WLMI/Readout.lean) and [cost of a run](../WLMI/ReportRun.lean).

## 1 Introduction

| Paper | Lean declaration | Source file |
|---|---|---|
| [§1.3](../paper/intro.tex#L230) | [`WLMI.uniform`](../WLMI.lean#L52) | `WLMI.lean:52` |

## 2 A costed arithmetic language

| Paper | Lean declaration | Source file |
|---|---|---|
| [§2.1](../paper/cost.tex#L35) | [`Setup.Prim`](../WLMI/Language/SetupOps.lean#L58) | `WLMI/Language/SetupOps.lean:58` |
| [§2.1](../paper/cost.tex#L36) | [`Twin.Instruction`](../WLMI/Language/Skeleton.lean#L9) | `WLMI/Language/Skeleton.lean:9` |
| [§2.2](../paper/cost.tex#L54) | [`Build.limit`](../WLMI/Language/Meter.lean#L13) | `WLMI/Language/Meter.lean:13` |
| [§2.2](../paper/cost.tex#L73) | [`Model.Log.eval_watch`](../WLMI/Language/Clock.lean#L50) | `WLMI/Language/Clock.lean:50` |
| [§2.3](../paper/cost.tex#L91) | [`run`](../WLMI/ReportRun.lean#L21) | `WLMI/ReportRun.lean:21` |
| [§2.3](../paper/cost.tex#L112) | [`run_cost`](../WLMI/ReportRun.lean#L41) | `WLMI/ReportRun.lean:41` |
| [§2.3](../paper/cost.tex#L112) | [`Twin.steps_eval`](../WLMI/Language/Direct.lean#L77) | `WLMI/Language/Direct.lean:77` |
| [§2.3](../paper/cost.tex#L118) | [`Build`](../WLMI/Language/Model.lean#L198) | `WLMI/Language/Model.lean:198` |
| [§2.3](../paper/cost.tex#L127) | [`Model.Cmd.schedule_eq`](../WLMI/Language/Clock.lean#L187) | `WLMI/Language/Clock.lean:187` |
| [§2.3](../paper/cost.tex#L127) | [`Twin.Program.erased`](../WLMI/Language/InterpretRun.lean#L24) | `WLMI/Language/InterpretRun.lean:24` |
| [§2.3](../paper/cost.tex#L128) | [`Twin.exact_cost`](../WLMI/Language/Direct.lean#L86) | `WLMI/Language/Direct.lean:86` |

## 3 Row prices and deterministic augmentation

| Paper | Lean declaration | Source file |
|---|---|---|
| [§3.1](../paper/fallback.tex#L37) | [`Indep.support`](../WLMI/Spec.lean#L100) | `WLMI/Spec.lean:100` |
| [§3.1](../paper/fallback.tex#L37) | [`Dual.upper`](../WLMI/Fallback/Scan.lean#L122) | `WLMI/Fallback/Scan.lean:122` |
| [§3.1](../paper/fallback.tex#L38) | [`Dual.attained`](../WLMI/Fallback/Scan.lean#L133) | `WLMI/Fallback/Scan.lean:133` |
| [§3.2](../paper/fallback.tex#L108) | [`Bounded.change`](../WLMI/Fallback/Augment.lean#L248) | `WLMI/Fallback/Augment.lean:248` |
| [§3.2](../paper/fallback.tex#L117) | [`Tight.survives`](../WLMI/Fallback/Augment.lean#L265) | `WLMI/Fallback/Augment.lean:265` |
| [§3.2](../paper/fallback.tex#L121) | [`Trail.run`](../WLMI/Fallback/Augment.lean#L461) | `WLMI/Fallback/Augment.lean:461` |
| [§3.2](../paper/fallback.tex#L152) | [`deterministic_bound`](../WLMI/Fallback/SolverCost.lean#L504) | `WLMI/Fallback/SolverCost.lean:504` |
| [§3.2](../paper/fallback.tex#L153) | [`Cert.generateCode`](../WLMI/Fallback/TraceCost.lean#L406) | `WLMI/Fallback/TraceCost.lean:406` |

## 4 From two objectives to a checkable basis

| Paper | Lean declaration | Source file |
|---|---|---|
| [§4.1](../paper/bridge.tex#L50) | [`Dummy.Hits`](../WLMI/Trials/DummyCount.lean#L33) | `WLMI/Trials/DummyCount.lean:33` |
| [§4.1](../paper/bridge.tex#L50) | [`Dummy.hit`](../WLMI/Trials/DummyCount.lean#L36) | `WLMI/Trials/DummyCount.lean:36` |
| [§4.2](../paper/bridge.tex#L82) | [`Border.sound`](../WLMI/Trials/BorderTrial.lean#L55) | `WLMI/Trials/BorderTrial.lean:55` |
| [§4.2](../paper/bridge.tex#L82) | [`Border.enough`](../WLMI/Trials/BorderTrial.lean#L72) | `WLMI/Trials/BorderTrial.lean:72` |
| [§4.3](../paper/bridge.tex#L121) | [`Skin.restore`](../WLMI/Pairs/SkinStart.lean#L110) | `WLMI/Pairs/SkinStart.lean:110` |
| [§4.3](../paper/bridge.tex#L146) | [`Border.offer`](../WLMI/Trials/BorderOut.lean#L237) | `WLMI/Trials/BorderOut.lean:237` |

## 5 Removing the dependence on weight magnitudes

| Paper | Lean declaration | Source file |
|---|---|---|
| [§5.1](../paper/weights.tex#L36) | [`Skin.initial`](../WLMI/Pairs/SkinStart.lean#L15) | `WLMI/Pairs/SkinStart.lean:15` |
| [§5.1](../paper/weights.tex#L83) | [`Filter.trans`](../WLMI/Pairs/Filtration.lean#L204) | `WLMI/Pairs/Filtration.lean:204` |
| [§5.2](../paper/weights.tex#L108) | [`Feeds`](../WLMI/Weights/Policy.lean#L123) | `WLMI/Weights/Policy.lean:123` |
| [§5.2](../paper/weights.tex#L108) | [`Answers`](../WLMI/Weights/Policy.lean#L120) | `WLMI/Weights/Policy.lean:120` |
| [§5.2](../paper/weights.tex#L109) | [`Bonds`](../WLMI/Pairs/Bonds.lean#L356) | `WLMI/Pairs/Bonds.lean:356` |
| [§5.2](../paper/weights.tex#L128) | [`terrace`](../WLMI/Pairs/LeadingResponse.lean#L378) | `WLMI/Pairs/LeadingResponse.lean:378` |
| [§5.2](../paper/weights.tex#L128) | [`Response.success`](../WLMI/Pairs/BridgeCost.lean#L49) | `WLMI/Pairs/BridgeCost.lean:49` |
| [§5.3](../paper/weights.tex#L230) | [`Respect.trim_ok`](../WLMI/Pairs/BoardRate.lean#L325) | `WLMI/Pairs/BoardRate.lean:325` |
| [§5.3](../paper/weights.tex#L230) | [`Board.rebase_ok`](../WLMI/Pairs/BoardRate.lean#L82) | `WLMI/Pairs/BoardRate.lean:82` |
| [§5.4](../paper/weights.tex#L277) | [`repair_labels`](../WLMI/Pairs/Repair.lean#L205) | `WLMI/Pairs/Repair.lean:205` |
| [§5.4](../paper/weights.tex#L313) | [`Recover.sew_ok`](../WLMI/Recursion/RepairSew.lean#L123) | `WLMI/Recursion/RepairSew.lean:123` |
| [§5.5](../paper/weights.tex#L321) | [`Ball.quantile`](../WLMI/Weights/Quantile.lean#L277) | `WLMI/Weights/Quantile.lean:277` |
| [§5.5](../paper/weights.tex#L321) | [`Flag.fitter`](../WLMI/Weights/Scales.lean#L115) | `WLMI/Weights/Scales.lean:115` |
| [§5.6](../paper/weights.tex#L415) | [`Survey.few`](../WLMI/Recursion/SurveyTools.lean#L88) | `WLMI/Recursion/SurveyTools.lean:88` |
| [§5.6](../paper/weights.tex#L457) | [`Survey.universal`](../WLMI/Weights/Represent.lean#L465) | `WLMI/Weights/Represent.lean:465` |
| [§5.7](../paper/weights.tex#L489) | [`Hard.progress`](../WLMI/Weights/Scales.lean#L236) | `WLMI/Weights/Scales.lean:236` |
| [§5.7](../paper/weights.tex#L547) | [`GoalScale`](../WLMI/Weights/Scales.lean#L307) | `WLMI/Weights/Scales.lean:307` |
| [§5.7](../paper/weights.tex#L547) | [`Flag.pays_next`](../WLMI/Weights/Tiers.lean#L234) | `WLMI/Weights/Tiers.lean:234` |
| [§5.7](../paper/weights.tex#L547) | [`Flag.combine`](../WLMI/Weights/Tiers.lean#L291) | `WLMI/Weights/Tiers.lean:291` |
| [§5.8](../paper/weights.tex#L594) | [`Tiers.fits`](../WLMI/Weights/Tiers.lean#L378) | `WLMI/Weights/Tiers.lean:378` |
| [§5.8](../paper/weights.tex#L594) | [`Scale.bridge`](../WLMI/Recursion/LongRisk.lean#L75) | `WLMI/Recursion/LongRisk.lean:75` |
| [§5.8](../paper/weights.tex#L606) | [`Local.round_bound`](../WLMI/Recursion/LocalTheorem.lean#L191) | `WLMI/Recursion/LocalTheorem.lean:191` |
| [§5.8](../paper/weights.tex#L607) | [`Local.tape_bound`](../WLMI/Recursion/LocalTheorem.lean#L207) | `WLMI/Recursion/LocalTheorem.lean:207` |
| [§5.8](../paper/weights.tex#L622) | [`Tiers.paired`](../WLMI/Weights/DenseCall.lean#L78) | `WLMI/Weights/DenseCall.lean:78` |
| [§5.8](../paper/weights.tex#L637) | [`Skin.Local.run`](../WLMI/Recursion/LocalTheorem.lean#L301) | `WLMI/Recursion/LocalTheorem.lean:301` |
| [§5.8](../paper/weights.tex#L658) | [`Rates.repair`](../WLMI/Recursion/LongLevel.lean#L119) | `WLMI/Recursion/LongLevel.lean:119` |
| [§5.8](../paper/weights.tex#L658) | [`Rates.auxiliary`](../WLMI/Recursion/LongLevel.lean#L135) | `WLMI/Recursion/LongLevel.lean:135` |
| [§5.8](../paper/weights.tex#L658) | [`Rates.lifting`](../WLMI/Recursion/LongLevel.lean#L178) | `WLMI/Recursion/LongLevel.lean:178` |
| [§5.8](../paper/weights.tex#L669) | [`Skin.Long.Rates.solve`](../WLMI/Recursion/LongSolve.lean#L52) | `WLMI/Recursion/LongSolve.lean:52` |

## 6 Priced search on pairs

| Paper | Lean declaration | Source file |
|---|---|---|
| [§6.1](../paper/search.tex#L104) | [`Copanel.difference`](../WLMI/Scaling/WarmReturn.lean#L48) | `WLMI/Scaling/WarmReturn.lean:48` |
| [§6.1](../paper/search.tex#L104) | [`Mild.energy`](../WLMI/Scaling/WarmReturn.lean#L203) | `WLMI/Scaling/WarmReturn.lean:203` |
| [§6.1](../paper/search.tex#L104) | [`Fit.real_basis`](../WLMI/Scaling/Seats.lean#L454) | `WLMI/Scaling/Seats.lean:454` |
| [§6.1](../paper/search.tex#L105) | [`Rounded.more`](../WLMI/Scaling/LayerTheorem.lean#L47) | `WLMI/Scaling/LayerTheorem.lean:47` |
| [§6.2](../paper/search.tex#L224) | [`Layer.Good`](../WLMI/Scaling/LayerRun.lean#L29) | `WLMI/Scaling/LayerRun.lean:29` |
| [§6.2](../paper/search.tex#L225) | [`Layer.BestArc`](../WLMI/Scaling/LayerRun.lean#L40) | `WLMI/Scaling/LayerRun.lean:40` |
| [§6.2](../paper/search.tex#L226) | [`Good.afterL`](../WLMI/Scaling/LayerRun.lean#L60) | `WLMI/Scaling/LayerRun.lean:60` |
| [§6.2](../paper/search.tex#L226) | [`Good.afterR`](../WLMI/Scaling/LayerRun.lean#L75) | `WLMI/Scaling/LayerRun.lean:75` |
| [§6.2](../paper/search.tex#L227) | [`BestArc.preserve`](../WLMI/Scaling/LayerRun.lean#L162) | `WLMI/Scaling/LayerRun.lean:162` |
| [§6.2](../paper/search.tex#L228) | [`Running.progress`](../WLMI/Scaling/LayerPhase.lean#L365) | `WLMI/Scaling/LayerPhase.lean:365` |
| [§6.3](../paper/search.tex#L289) | [`Layer.Anchor.main`](../WLMI/Scaling/LayerValue.lean#L406) | `WLMI/Scaling/LayerValue.lean:406` |
| [§6.3](../paper/search.tex#L290) | [`At.debit`](../WLMI/Scaling/LayerDigit.lean#L295) | `WLMI/Scaling/LayerDigit.lean:295` |
| [§6.3](../paper/search.tex#L290) | [`Joint.balance`](../WLMI/Scaling/LayerDigit.lean#L305) | `WLMI/Scaling/LayerDigit.lean:305` |
| [§6.3](../paper/search.tex#L291) | [`Layer.digit`](../WLMI/Scaling/LayerDigit.lean#L365) | `WLMI/Scaling/LayerDigit.lean:365` |
| [§6.4](../paper/search.tex#L315) | [`Portal.run_ok`](../WLMI/Distances/PortalOpen.lean#L40) | `WLMI/Distances/PortalOpen.lean:40` |
| [§6.4](../paper/search.tex#L337) | [`Sketch.detection`](../WLMI/Distances/SketchPool.lean#L69) | `WLMI/Distances/SketchPool.lean:69` |
| [§6.4](../paper/search.tex#L367) | [`Conga.Covers`](../WLMI/Distances/CongaCover.lean#L31) | `WLMI/Distances/CongaCover.lean:31` |
| [§6.4](../paper/search.tex#L368) | [`Conga.amortized`](../WLMI/Distances/CongaTower.lean#L289) | `WLMI/Distances/CongaTower.lean:289` |
| [§6.4](../paper/search.tex#L369) | [`Portal.time_le`](../WLMI/Distances/PortalOpen.lean#L55) | `WLMI/Distances/PortalOpen.lean:55` |
| [§6.5](../paper/search.tex#L407) | [`Delay.attach_ok`](../WLMI/Delay/DelayVector.lean#L251) | `WLMI/Delay/DelayVector.lean:251` |
| [§6.5](../paper/search.tex#L417) | [`Spine.supply`](../WLMI/Delay/SpineOpen.lean#L25) | `WLMI/Delay/SpineOpen.lean:25` |
| [§6.5](../paper/search.tex#L453) | [`Spine.Covers.recover`](../WLMI/Delay/SpineKeep.lean#L199) | `WLMI/Delay/SpineKeep.lean:199` |
| [§6.5](../paper/search.tex#L454) | [`Spine.Kept.after`](../WLMI/Delay/SpineKeep.lean#L370) | `WLMI/Delay/SpineKeep.lean:370` |
| [§6.6](../paper/search.tex#L512) | [`Panel.spike_split`](../WLMI/Blocking/PanelJournal.lean#L31) | `WLMI/Blocking/PanelJournal.lean:31` |
| [§6.6](../paper/search.tex#L518) | [`Menu.space`](../WLMI/Blocking/MenuAccount.lean#L15) | `WLMI/Blocking/MenuAccount.lean:15` |
| [§6.6](../paper/search.tex#L546) | [`Chase.replay`](../WLMI/Flow/ChaseLive.lean#L51) | `WLMI/Flow/ChaseLive.lean:51` |
| [§6.6](../paper/search.tex#L574) | [`Panel.Tracks.between`](../WLMI/Blocking/PanelBasic.lean#L248) | `WLMI/Blocking/PanelBasic.lean:248` |
| [§6.6](../paper/search.tex#L575) | [`Bands.Scene.piece_ok`](../WLMI/Blocking/BandsLeaf.lean#L356) | `WLMI/Blocking/BandsLeaf.lean:356` |
| [§6.7](../paper/search.tex#L621) | [`Menu.Choice.thin`](../WLMI/Blocking/Menu.lean#L91) | `WLMI/Blocking/Menu.lean:91` |
| [§6.7](../paper/search.tex#L622) | [`Menu.Supply.products`](../WLMI/Blocking/MenuAccount.lean#L84) | `WLMI/Blocking/MenuAccount.lean:84` |
| [§6.7](../paper/search.tex#L639) | [`Flow.Run`](../WLMI/Flow/FlowCount.lean#L35) | `WLMI/Flow/FlowCount.lean:35` |
| [§6.7](../paper/search.tex#L639) | [`Bands.assemble`](../WLMI/Blocking/BandsLine.lean#L381) | `WLMI/Blocking/BandsLine.lean:381` |
| [§6.7](../paper/search.tex#L674) | [`Flow.Regulated.gap`](../WLMI/Flow/FlowRate.lean#L286) | `WLMI/Flow/FlowRate.lean:286` |
| [§6.7](../paper/search.tex#L701) | [`Flow.bill_branch`](../WLMI/Flow/FlowRate.lean#L421) | `WLMI/Flow/FlowRate.lean:421` |
| [§6.7](../paper/search.tex#L713) | [`Flow.rate`](../WLMI/Flow/FlowRate.lean#L359) | `WLMI/Flow/FlowRate.lean:359` |
| [§6.7](../paper/search.tex#L721) | [`Flow.Shape.bound`](../WLMI/Flow/FlowLimit.lean#L414) | `WLMI/Flow/FlowLimit.lean:414` |
| [§6.8](../paper/search.tex#L754) | [`Menu.program_ok`](../WLMI/Blocking/MenuPhase.lean#L65) | `WLMI/Blocking/MenuPhase.lean:65` |
| [§6.8](../paper/search.tex#L768) | [`Copanel.publish_ok`](../WLMI/Scaling/WarmPublish.lean#L174) | `WLMI/Scaling/WarmPublish.lean:174` |

## 7 From tensor identities to costed matrix algorithms

| Paper | Lean declaration | Source file |
|---|---|---|
| [§7.1](../paper/products.tex#L33) | [`Integral.witness`](../OAI/LinearAlgebra/MatrixExponent/Integral/UpperBound.lean#L307) | `OAI/LinearAlgebra/MatrixExponent/Integral/UpperBound.lean:307` |
| [§7.1](../paper/products.tex#L58) | [`MM.seed`](../WLMI/Algebra/Seed.lean#L18) | `WLMI/Algebra/Seed.lean:18` |
| [§7.1](../paper/products.tex#L59) | [`MM.shapes`](../WLMI/Algebra/DelayShapes.lean#L71) | `WLMI/Algebra/DelayShapes.lean:71` |
| [§7.1](../paper/products.tex#L59) | [`Spine.supply`](../WLMI/Delay/SpineOpen.lean#L25) | `WLMI/Delay/SpineOpen.lean:25` |
| [§7.1](../paper/products.tex#L59) | [`MM.Family.ofScale`](../WLMI/Algebra/DelayShapes.lean#L39) | `WLMI/Algebra/DelayShapes.lean:39` |
| [§7.1](../paper/products.tex#L113) | [`Gauss.sweep_full`](../WLMI/Algebra/Sweep.lean#L303) | `WLMI/Algebra/Sweep.lean:303` |
| [§7.1](../paper/products.tex#L113) | [`Gauss.eliminate`](../WLMI/Algebra/Inverse.lean#L304) | `WLMI/Algebra/Inverse.lean:304` |
| [§7.2](../paper/products.tex#L137) | [`Design.generated_products`](../WLMI/Products/SemiUniform.lean#L218) | `WLMI/Products/SemiUniform.lean:218` |
| [§7.2](../paper/products.tex#L138) | [`Weave.JointFast`](../WLMI/Tensors/ProductInterface.lean#L151) | `WLMI/Tensors/ProductInterface.lean:151` |
| [§7.3](../paper/products.tex#L200) | [`Efficient.kr`](../WLMI/Circuits/UniformStep.lean#L145) | `WLMI/Circuits/UniformStep.lean:145` |
| [§7.3](../paper/products.tex#L200) | [`repeat_step`](../WLMI/Circuits/LocalChange.lean#L119) | `WLMI/Circuits/LocalChange.lean:119` |
| [§7.3](../paper/products.tex#L275) | [`Design.arrow_split`](../WLMI/Circuits/FamilyWave.lean#L67) | `WLMI/Circuits/FamilyWave.lean:67` |
| [§7.4](../paper/products.tex#L292) | [`Cycle.schedule`](../WLMI/Circuits/FamilyReuse.lean#L179) | `WLMI/Circuits/FamilyReuse.lean:179` |
| [§7.5](../paper/products.tex#L475) | [`Primer.supply`](../WLMI/Circuits/CapsuleBound.lean#L195) | `WLMI/Circuits/CapsuleBound.lean:195` |
| [§7.5](../paper/products.tex#L494) | [`Design.tune`](../WLMI/Circuits/CapsuleBound.lean#L324) | `WLMI/Circuits/CapsuleBound.lean:324` |
| [§7.6](../paper/products.tex#L536) | [`Auditor.code`](../WLMI/Circuits/AuditValid.lean#L263) | `WLMI/Circuits/AuditValid.lean:263` |
| [§7.6](../paper/products.tex#L536) | [`Expr.lock`](../WLMI/Circuits/SlotSeal.lean#L135) | `WLMI/Circuits/SlotSeal.lean:135` |
| [§7.6](../paper/products.tex#L536) | [`Capsule.builder`](../WLMI/Circuits/CapsuleBound.lean#L494) | `WLMI/Circuits/CapsuleBound.lean:494` |
| [§7.7](../paper/products.tex#L587) | [`Power.tasksMeter`](../WLMI/Products/ArrayDot.lean#L55) | `WLMI/Products/ArrayDot.lean:55` |
| [§7.7](../paper/products.tex#L589) | [`Power.tasksCode`](../WLMI/Products/ArrayDot.lean#L73) | `WLMI/Products/ArrayDot.lean:73` |
| [§7.7](../paper/products.tex#L594) | [`Factory.price_bound`](../WLMI/Products/SemiUniform.lean#L177) | `WLMI/Products/SemiUniform.lean:177` |
| [§7.7](../paper/products.tex#L595) | [`Setup.Offer.catalog`](../WLMI/Generator/StageGrant.lean#L85) | `WLMI/Generator/StageGrant.lean:85` |

## 8 A bounded trial over an arbitrary field

| Paper | Lean declaration | Source file |
|---|---|---|
| [§8.1](../paper/field.tex#L22) | [`drawCode`](../WLMI/Pairs/Radix.lean#L122) | `WLMI/Pairs/Radix.lean:122` |
| [§8.1](../paper/field.tex#L36) | [`Usually.fiber`](../WLMI/Random/Shared.lean#L415) | `WLMI/Random/Shared.lean:415` |
| [§8.1](../paper/field.tex#L36) | [`Jet.Gives.link`](../WLMI/Random/JetFold.lean#L78) | `WLMI/Random/JetFold.lean:78` |
| [§8.1](../paper/field.tex#L100) | [`Flag.shield_event`](../WLMI/Pairs/Bonds.lean#L193) | `WLMI/Pairs/Bonds.lean:193` |
| [§8.1](../paper/field.tex#L101) | [`Flag.reliable`](../WLMI/Pairs/Touch.lean#L401) | `WLMI/Pairs/Touch.lean:401` |
| [§8.1](../paper/field.tex#L107) | [`Protect.transport`](../WLMI/Pairs/Bonds.lean#L177) | `WLMI/Pairs/Bonds.lean:177` |
| [§8.2](../paper/field.tex#L151) | [`Skin.downUp_ok`](../WLMI/Pairs/SkinCall.lean#L399) | `WLMI/Pairs/SkinCall.lean:399` |
| [§8.2](../paper/field.tex#L152) | [`Skin.downUp_cost`](../WLMI/Pairs/SkinCall.lean#L369) | `WLMI/Pairs/SkinCall.lean:369` |
| [§8.2](../paper/field.tex#L184) | [`Tiers.digit_fail`](../WLMI/Weights/TiersStep.lean#L118) | `WLMI/Weights/TiersStep.lean:118` |
| [§8.2](../paper/field.tex#L184) | [`Local.digit_fail`](../WLMI/Recursion/LocalTime.lean#L242) | `WLMI/Recursion/LocalTime.lean:242` |
| [§8.2](../paper/field.tex#L184) | [`Scale.survey`](../WLMI/Recursion/LongRisk.lean#L317) | `WLMI/Recursion/LongRisk.lean:317` |
| [§8.2](../paper/field.tex#L185) | [`Scale.digit`](../WLMI/Recursion/LongRisk.lean#L334) | `WLMI/Recursion/LongRisk.lean:334` |
| [§8.2](../paper/field.tex#L228) | [`Split.twice_ok`](../WLMI/Recursion/SkinTools.lean#L174) | `WLMI/Recursion/SkinTools.lean:174` |
| [§8.2](../paper/field.tex#L234) | [`Resources.uniform_candidate`](../WLMI/Trials/OuterCandidate.lean#L205) | `WLMI/Trials/OuterCandidate.lean:205` |
| [§8.2](../paper/field.tex#L235) | [`Epilogue.half`](../WLMI/Trials/OuterCandidate.lean#L71) | `WLMI/Trials/OuterCandidate.lean:71` |
| [§8.3](../paper/field.tex#L311) | [`many_guides`](../WLMI/Extension/GuideGates.lean#L156) | `WLMI/Extension/GuideGates.lean:156` |
| [§8.3](../paper/field.tex#L311) | [`enough_tickets`](../WLMI/Extension/GuideGates.lean#L268) | `WLMI/Extension/GuideGates.lean:268` |
| [§8.3](../paper/field.tex#L311) | [`Uniform.generator`](../WLMI/Extension/GuideGates.lean#L336) | `WLMI/Extension/GuideGates.lean:336` |
| [§8.4](../paper/field.tex#L380) | [`Cmd.thread_run`](../WLMI/Extension/ThreadTime.lean#L219) | `WLMI/Extension/ThreadTime.lean:219` |
| [§8.4](../paper/field.tex#L380) | [`Cmd.uniform_run`](../WLMI/Language/Toll.lean#L91) | `WLMI/Language/Toll.lean:91` |
| [§8.4](../paper/field.tex#L385) | [`Uniform.shell`](../WLMI/Extension/RollTrial.lean#L30) | `WLMI/Extension/RollTrial.lean:30` |
| [§8.4](../paper/field.tex#L389) | [`roll_paired`](../WLMI/Extension/RollTrial.lean#L404) | `WLMI/Extension/RollTrial.lean:404` |
| [§8.4](../paper/field.tex#L403) | [`roll_embedded`](../WLMI/Extension/RollTrial.lean#L454) | `WLMI/Extension/RollTrial.lean:454` |
| [§8.5](../paper/field.tex#L446) | [`Dummy.Hits`](../WLMI/Trials/DummyCount.lean#L33) | `WLMI/Trials/DummyCount.lean:33` |
| [§8.5](../paper/field.tex#L453) | [`single_success`](../WLMI/Trials/Single.lean#L153) | `WLMI/Trials/Single.lean:153` |
| [§8.5](../paper/field.tex#L460) | [`both_safe`](../WLMI/Trials/SharedGoals.lean#L21) | `WLMI/Trials/SharedGoals.lean:21` |
| [§8.5](../paper/field.tex#L460) | [`both_success`](../WLMI/Trials/SharedGoals.lean#L57) | `WLMI/Trials/SharedGoals.lean:57` |
| [§8.5](../paper/field.tex#L461) | [`Resources.oneBound`](../WLMI/Trials/RetryBound.lean#L109) | `WLMI/Trials/RetryBound.lean:109` |

## 9 Removing restrictions on the aspect ratio

| Paper | Lean declaration | Source file |
|---|---|---|
| [§9.1](../paper/aspect.tex#L26) | [`core_size`](../WLMI/Reduction/Gate.lean#L372) | `WLMI/Reduction/Gate.lean:372` |
| [§9.1](../paper/aspect.tex#L27) | [`core_covers`](../WLMI/Reduction/Gate.lean#L390) | `WLMI/Reduction/Gate.lean:390` |
| [§9.1](../paper/aspect.tex#L58) | [`Reduce.certifyCode`](../WLMI/Reduction/Wide.lean#L40) | `WLMI/Reduction/Wide.lean:40` |
| [§9.2](../paper/aspect.tex#L97) | [`Elim.history`](../WLMI/Reduction/Layout.lean#L98) | `WLMI/Reduction/Layout.lean:98` |
| [§9.2](../paper/aspect.tex#L128) | [`aggregateCode`](../WLMI/Reduction/Aggregate.lean#L79) | `WLMI/Reduction/Aggregate.lean:79` |
| [§9.2](../paper/aspect.tex#L128) | [`wide_time`](../WLMI/Reduction/Wide.lean#L262) | `WLMI/Reduction/Wide.lean:262` |
| [§9.2](../paper/aspect.tex#L128) | [`trial_ok`](../WLMI/Reduction/Wide.lean#L301) | `WLMI/Reduction/Wide.lean:301` |
| [§9.3](../paper/aspect.tex#L142) | [`Tall.liftAnswer`](../WLMI/Reduction/TallRate.lean#L205) | `WLMI/Reduction/TallRate.lean:205` |

## 10 Repetition, uniform generation and the main bound

| Paper | Lean declaration | Source file |
|---|---|---|
| [§10.1](../paper/assembly.tex#L31) | [`LV.cutoff_exact`](../WLMI/Random/Runtime.lean#L292) | `WLMI/Random/Runtime.lean:292` |
| [§10.1](../paper/assembly.tex#L66) | [`Resources.enough`](../WLMI/Trials/Universal.lean#L70) | `WLMI/Trials/Universal.lean:70` |
| [§10.2](../paper/assembly.tex#L119) | [`Start.setup_ok`](../WLMI/Generator/SetupStart.lean#L444) | `WLMI/Generator/SetupStart.lean:444` |
| [§10.2](../paper/assembly.tex#L130) | [`Ix.degree`](../WLMI/Generator/StageTrials.lean#L51) | `WLMI/Generator/StageTrials.lean:51` |
| [§10.2](../paper/assembly.tex#L151) | [`Makes.halves`](../WLMI/Generator/Linear/StageHalves.lean#L465) | `WLMI/Generator/Linear/StageHalves.lean:465` |
| [§10.2](../paper/assembly.tex#L169) | [`Request.widths`](../WLMI/Generator/StageEntry.lean#L65) | `WLMI/Generator/StageEntry.lean:65` |
| [§10.2](../paper/assembly.tex#L175) | [`Setup.Offer.catalog`](../WLMI/Generator/StageGrant.lean#L85) | `WLMI/Generator/StageGrant.lean:85` |
| [§10.2](../paper/assembly.tex#L185) | [`Request.package`](../WLMI/Generator/StageEntry.lean#L123) | `WLMI/Generator/StageEntry.lean:123` |
| [§10.2](../paper/assembly.tex#L186) | [`Request.candidate`](../WLMI/Generator/StageEntry.lean#L140) | `WLMI/Generator/StageEntry.lean:140` |
| [§10.2](../paper/assembly.tex#L186) | [`Request.all`](../WLMI/Generator/StageDimensions.lean#L46) | `WLMI/Generator/StageDimensions.lean:46` |
| [§10.2](../paper/assembly.tex#L188) | [`Setup.prepared`](../WLMI/Prepared.lean#L42) | `WLMI/Prepared.lean:42` |
| [§10.3](../paper/assembly.tex#L213) | [`Scalar.restrict_input`](../WLMI/Transfer/FiniteScalars.lean#L16) | `WLMI/Transfer/FiniteScalars.lean:16` |
| [§10.3](../paper/assembly.tex#L213) | [`solution`](../WLMI/FullRun.lean#L17) | `WLMI/FullRun.lean:17` |
| [§10.3](../paper/assembly.tex#L233) | [`WLMI.uniform`](../WLMI.lean#L52) | `WLMI.lean:52` |


## 11 Formal verification and scope

The [extended formulation](../Audit.lean#L12) compares the public theorem with the determinant, independence and sum conditions. The [audit guide](audit.md) explains the axiom check, the local declaration traversal, and what a fresh kernel replay establishes. The [edge cases](../tests/EdgeCases.lean) specialize the public theorem to boundary dimensions and a signed weight.
