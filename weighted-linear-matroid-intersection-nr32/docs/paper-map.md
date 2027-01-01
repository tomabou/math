# From the paper to the Lean declarations

[Paper](../paper/main.pdf) · [Theorem](../WLMI.lean) · [Expanded specification](../Audit.lean) · [Proof guide](technical-note.md) · [Reproduction](audit.md)

The first link in each row opens the TeX paragraph that cites the declaration. The second opens the corresponding source line in the Lean development. These are navigation aids for this revision. A paragraph can combine several formal results, and the use of a name does not mean that Lean has checked the surrounding prose.

After building the library, run `lake env lean scripts/CheckPaper.lean` to check the TeX citations and the linked locations against the compiled declarations. A leading `WLMI.` is omitted for most names.

For the main result, start with [the complete statement](../WLMI.lean) and [its expanded form](../Audit.lean), then read the [input](../WLMI/Spec.lean), [membership arrays](../WLMI/Readout.lean) and [cost of a run](../WLMI/ReportRun.lean).

## 1 Introduction

| Paper | Lean declaration | Source file |
|---|---|---|
| [§1.1](../paper/intro.tex#L123) | [`WLMI.uniform_rational`](../WLMI.lean#L120) | `WLMI.lean:120` |
| [§1.3](../paper/intro.tex#L251) | [`WLMI.uniform_rational`](../WLMI.lean#L120) | `WLMI.lean:120` |
| [§1.3](../paper/intro.tex#L252) | [`WLMI.uniform`](../WLMI.lean#L145) | `WLMI.lean:145` |

## 2 A costed arithmetic language

| Paper | Lean declaration | Source file |
|---|---|---|
| [§2.1](../paper/cost.tex#L35) | [`Setup.Prim`](../WLMI/Language/SetupOps.lean#L58) | `WLMI/Language/SetupOps.lean:58` |
| [§2.1](../paper/cost.tex#L36) | [`Twin.Instruction`](../WLMI/Language/Skeleton.lean#L9) | `WLMI/Language/Skeleton.lean:9` |
| [§2.2](../paper/cost.tex#L54) | [`Model.Build.limit`](../WLMI/Language/Meter.lean#L13) | `WLMI/Language/Meter.lean:13` |
| [§2.2](../paper/cost.tex#L73) | [`Model.Log.eval_watch`](../WLMI/Language/Clock.lean#L50) | `WLMI/Language/Clock.lean:50` |
| [§2.3](../paper/cost.tex#L91) | [`WLMI.run`](../WLMI/ReportRun.lean#L21) | `WLMI/ReportRun.lean:21` |
| [§2.3](../paper/cost.tex#L112) | [`WLMI.run_cost`](../WLMI/ReportRun.lean#L41) | `WLMI/ReportRun.lean:41` |
| [§2.3](../paper/cost.tex#L112) | [`Twin.steps_eval`](../WLMI/Language/Direct.lean#L77) | `WLMI/Language/Direct.lean:77` |
| [§2.3](../paper/cost.tex#L118) | [`Model.Build`](../WLMI/Language/Model.lean#L198) | `WLMI/Language/Model.lean:198` |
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
| [§3.2](../paper/fallback.tex#L152) | [`WLMI.deterministic_bound`](../WLMI/Fallback/SolverCost.lean#L504) | `WLMI/Fallback/SolverCost.lean:504` |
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
| [§5.1](../paper/weights.tex#L83) | [`Flag.Filter.trans`](../WLMI/Pairs/Filtration.lean#L204) | `WLMI/Pairs/Filtration.lean:204` |
| [§5.2](../paper/weights.tex#L108) | [`Flag.Feeds`](../WLMI/Weights/Policy.lean#L123) | `WLMI/Weights/Policy.lean:123` |
| [§5.2](../paper/weights.tex#L108) | [`Flag.Answers`](../WLMI/Weights/Policy.lean#L120) | `WLMI/Weights/Policy.lean:120` |
| [§5.2](../paper/weights.tex#L109) | [`Flag.Bonds`](../WLMI/Pairs/Bonds.lean#L356) | `WLMI/Pairs/Bonds.lean:356` |
| [§5.2](../paper/weights.tex#L128) | [`Flag.terrace`](../WLMI/Pairs/LeadingResponse.lean#L378) | `WLMI/Pairs/LeadingResponse.lean:378` |
| [§5.2](../paper/weights.tex#L128) | [`Flag.Response.success`](../WLMI/Pairs/BridgeCost.lean#L49) | `WLMI/Pairs/BridgeCost.lean:49` |
| [§5.3](../paper/weights.tex#L230) | [`Skin.Board.Respect.trim_ok`](../WLMI/Pairs/BoardRate.lean#L325) | `WLMI/Pairs/BoardRate.lean:325` |
| [§5.3](../paper/weights.tex#L230) | [`Skin.Board.rebase_ok`](../WLMI/Pairs/BoardRate.lean#L82) | `WLMI/Pairs/BoardRate.lean:82` |
| [§5.4](../paper/weights.tex#L277) | [`Flag.repair_labels`](../WLMI/Pairs/Repair.lean#L205) | `WLMI/Pairs/Repair.lean:205` |
| [§5.4](../paper/weights.tex#L313) | [`Recover.sew_ok`](../WLMI/Recursion/RepairSew.lean#L123) | `WLMI/Recursion/RepairSew.lean:123` |
| [§5.5](../paper/weights.tex#L321) | [`Ball.quantile`](../WLMI/Weights/Quantile.lean#L277) | `WLMI/Weights/Quantile.lean:277` |
| [§5.5](../paper/weights.tex#L321) | [`Flag.fitter`](../WLMI/Weights/Scales.lean#L115) | `WLMI/Weights/Scales.lean:115` |
| [§5.6](../paper/weights.tex#L415) | [`Survey.few`](../WLMI/Recursion/SurveyTools.lean#L88) | `WLMI/Recursion/SurveyTools.lean:88` |
| [§5.6](../paper/weights.tex#L457) | [`Survey.universal`](../WLMI/Weights/Represent.lean#L465) | `WLMI/Weights/Represent.lean:465` |
| [§5.7](../paper/weights.tex#L489) | [`Flag.Hard.progress`](../WLMI/Weights/Scales.lean#L236) | `WLMI/Weights/Scales.lean:236` |
| [§5.7](../paper/weights.tex#L554) | [`Flag.GoalScale`](../WLMI/Weights/Scales.lean#L307) | `WLMI/Weights/Scales.lean:307` |
| [§5.7](../paper/weights.tex#L554) | [`Flag.pays_next`](../WLMI/Weights/Tiers.lean#L234) | `WLMI/Weights/Tiers.lean:234` |
| [§5.7](../paper/weights.tex#L554) | [`Flag.combine`](../WLMI/Weights/Tiers.lean#L291) | `WLMI/Weights/Tiers.lean:291` |
| [§5.8](../paper/weights.tex#L601) | [`Flag.Tiers.fits`](../WLMI/Weights/Tiers.lean#L378) | `WLMI/Weights/Tiers.lean:378` |
| [§5.8](../paper/weights.tex#L601) | [`Skin.Long.Scale.bridge`](../WLMI/Recursion/LongRisk.lean#L75) | `WLMI/Recursion/LongRisk.lean:75` |
| [§5.8](../paper/weights.tex#L613) | [`Skin.Local.round_bound`](../WLMI/Recursion/LocalTheorem.lean#L191) | `WLMI/Recursion/LocalTheorem.lean:191` |
| [§5.8](../paper/weights.tex#L614) | [`Skin.Local.tape_bound`](../WLMI/Recursion/LocalTheorem.lean#L207) | `WLMI/Recursion/LocalTheorem.lean:207` |
| [§5.8](../paper/weights.tex#L629) | [`Flag.Tiers.paired`](../WLMI/Weights/DenseCall.lean#L78) | `WLMI/Weights/DenseCall.lean:78` |
| [§5.8](../paper/weights.tex#L644) | [`Skin.Local.run`](../WLMI/Recursion/LocalTheorem.lean#L301) | `WLMI/Recursion/LocalTheorem.lean:301` |
| [§5.8](../paper/weights.tex#L665) | [`Skin.Long.Rates.repair`](../WLMI/Recursion/LongLevel.lean#L119) | `WLMI/Recursion/LongLevel.lean:119` |
| [§5.8](../paper/weights.tex#L665) | [`Skin.Long.Rates.auxiliary`](../WLMI/Recursion/LongLevel.lean#L135) | `WLMI/Recursion/LongLevel.lean:135` |
| [§5.8](../paper/weights.tex#L665) | [`Skin.Long.Rates.lifting`](../WLMI/Recursion/LongLevel.lean#L178) | `WLMI/Recursion/LongLevel.lean:178` |
| [§5.8](../paper/weights.tex#L676) | [`Skin.Long.Rates.solve`](../WLMI/Recursion/LongSolve.lean#L52) | `WLMI/Recursion/LongSolve.lean:52` |

## 6 Priced search on pairs

| Paper | Lean declaration | Source file |
|---|---|---|
| [§6.1](../paper/search.tex#L106) | [`Copanel.difference`](../WLMI/Scaling/WarmReturn.lean#L48) | `WLMI/Scaling/WarmReturn.lean:48` |
| [§6.1](../paper/search.tex#L106) | [`Copanel.Mild.energy`](../WLMI/Scaling/WarmReturn.lean#L203) | `WLMI/Scaling/WarmReturn.lean:203` |
| [§6.1](../paper/search.tex#L106) | [`Copanel.Fit.real_basis`](../WLMI/Scaling/Seats.lean#L454) | `WLMI/Scaling/Seats.lean:454` |
| [§6.1](../paper/search.tex#L107) | [`Layer.Rounded.more`](../WLMI/Scaling/LayerTheorem.lean#L47) | `WLMI/Scaling/LayerTheorem.lean:47` |
| [§6.2](../paper/search.tex#L147) | [`Layer.origin_budget`](../WLMI/Scaling/LayerDigitCost.lean#L207) | `WLMI/Scaling/LayerDigitCost.lean:207` |
| [§6.2](../paper/search.tex#L148) | [`Layer.begin_budget`](../WLMI/Scaling/LayerDigitCost.lean#L271) | `WLMI/Scaling/LayerDigitCost.lean:271` |
| [§6.2](../paper/search.tex#L249) | [`Layer.Good`](../WLMI/Scaling/LayerRun.lean#L29) | `WLMI/Scaling/LayerRun.lean:29` |
| [§6.2](../paper/search.tex#L250) | [`Layer.BestArc`](../WLMI/Scaling/LayerRun.lean#L40) | `WLMI/Scaling/LayerRun.lean:40` |
| [§6.2](../paper/search.tex#L251) | [`Layer.Good.afterL`](../WLMI/Scaling/LayerRun.lean#L60) | `WLMI/Scaling/LayerRun.lean:60` |
| [§6.2](../paper/search.tex#L251) | [`Layer.Good.afterR`](../WLMI/Scaling/LayerRun.lean#L75) | `WLMI/Scaling/LayerRun.lean:75` |
| [§6.2](../paper/search.tex#L252) | [`Layer.BestArc.preserve`](../WLMI/Scaling/LayerRun.lean#L162) | `WLMI/Scaling/LayerRun.lean:162` |
| [§6.2](../paper/search.tex#L253) | [`Layer.Running.progress`](../WLMI/Scaling/LayerPhase.lean#L365) | `WLMI/Scaling/LayerPhase.lean:365` |
| [§6.3](../paper/search.tex#L318) | [`Layer.Anchor.main`](../WLMI/Scaling/LayerValue.lean#L406) | `WLMI/Scaling/LayerValue.lean:406` |
| [§6.3](../paper/search.tex#L319) | [`Layer.At.debit`](../WLMI/Scaling/LayerDigit.lean#L295) | `WLMI/Scaling/LayerDigit.lean:295` |
| [§6.3](../paper/search.tex#L319) | [`Layer.Joint.balance`](../WLMI/Scaling/LayerDigit.lean#L305) | `WLMI/Scaling/LayerDigit.lean:305` |
| [§6.3](../paper/search.tex#L320) | [`Layer.digit`](../WLMI/Scaling/LayerDigit.lean#L365) | `WLMI/Scaling/LayerDigit.lean:365` |
| [§6.4](../paper/search.tex#L345) | [`Portal.run_ok`](../WLMI/Distances/PortalOpen.lean#L40) | `WLMI/Distances/PortalOpen.lean:40` |
| [§6.4](../paper/search.tex#L367) | [`Sketch.detection`](../WLMI/Distances/SketchPool.lean#L69) | `WLMI/Distances/SketchPool.lean:69` |
| [§6.4](../paper/search.tex#L397) | [`Conga.Covers`](../WLMI/Distances/CongaCover.lean#L31) | `WLMI/Distances/CongaCover.lean:31` |
| [§6.4](../paper/search.tex#L398) | [`Conga.amortized`](../WLMI/Distances/CongaTower.lean#L289) | `WLMI/Distances/CongaTower.lean:289` |
| [§6.4](../paper/search.tex#L399) | [`Portal.time_le`](../WLMI/Distances/PortalOpen.lean#L55) | `WLMI/Distances/PortalOpen.lean:55` |
| [§6.5](../paper/search.tex#L437) | [`Delay.attach_ok`](../WLMI/Delay/DelayVector.lean#L251) | `WLMI/Delay/DelayVector.lean:251` |
| [§6.5](../paper/search.tex#L448) | [`Spine.supply`](../WLMI/Delay/SpineOpen.lean#L25) | `WLMI/Delay/SpineOpen.lean:25` |
| [§6.5](../paper/search.tex#L462) | [`MM.shapes`](../WLMI/Algebra/DelayShapes.lean#L71) | `WLMI/Algebra/DelayShapes.lean:71` |
| [§6.5](../paper/search.tex#L472) | [`Rapid.work_time`](../WLMI/Delay/RapidParameter.lean#L154) | `WLMI/Delay/RapidParameter.lean:154` |
| [§6.5](../paper/search.tex#L472) | [`Rapid.bill_time`](../WLMI/Delay/RapidParameter.lean#L177) | `WLMI/Delay/RapidParameter.lean:177` |
| [§6.5](../paper/search.tex#L498) | [`Spine.Covers.recover`](../WLMI/Delay/SpineKeep.lean#L199) | `WLMI/Delay/SpineKeep.lean:199` |
| [§6.5](../paper/search.tex#L499) | [`Spine.Kept.after`](../WLMI/Delay/SpineKeep.lean#L370) | `WLMI/Delay/SpineKeep.lean:370` |
| [§6.6](../paper/search.tex#L558) | [`Panel.spike_split`](../WLMI/Blocking/PanelJournal.lean#L31) | `WLMI/Blocking/PanelJournal.lean:31` |
| [§6.6](../paper/search.tex#L564) | [`Menu.space`](../WLMI/Blocking/MenuAccount.lean#L15) | `WLMI/Blocking/MenuAccount.lean:15` |
| [§6.6](../paper/search.tex#L602) | [`Chase.replay`](../WLMI/Flow/ChaseLive.lean#L51) | `WLMI/Flow/ChaseLive.lean:51` |
| [§6.6](../paper/search.tex#L630) | [`Panel.Tracks.between`](../WLMI/Blocking/PanelBasic.lean#L248) | `WLMI/Blocking/PanelBasic.lean:248` |
| [§6.6](../paper/search.tex#L631) | [`Bands.Scene.piece_ok`](../WLMI/Blocking/BandsLeaf.lean#L356) | `WLMI/Blocking/BandsLeaf.lean:356` |
| [§6.7](../paper/search.tex#L655) | [`Menu.index`](../WLMI/Blocking/MenuAccount.lean#L153) | `WLMI/Blocking/MenuAccount.lean:153` |
| [§6.7](../paper/search.tex#L656) | [`Menu.tableOf`](../WLMI/Blocking/MenuPhase.lean#L26) | `WLMI/Blocking/MenuPhase.lean:26` |
| [§6.7](../paper/search.tex#L681) | [`Menu.Choice.thin`](../WLMI/Blocking/Menu.lean#L91) | `WLMI/Blocking/Menu.lean:91` |
| [§6.7](../paper/search.tex#L682) | [`Menu.Supply.products`](../WLMI/Blocking/MenuAccount.lean#L84) | `WLMI/Blocking/MenuAccount.lean:84` |
| [§6.7](../paper/search.tex#L699) | [`Flow.Run`](../WLMI/Flow/FlowCount.lean#L35) | `WLMI/Flow/FlowCount.lean:35` |
| [§6.7](../paper/search.tex#L699) | [`Bands.assemble`](../WLMI/Blocking/BandsLine.lean#L381) | `WLMI/Blocking/BandsLine.lean:381` |
| [§6.7](../paper/search.tex#L734) | [`Flow.Regulated.gap`](../WLMI/Flow/FlowRate.lean#L286) | `WLMI/Flow/FlowRate.lean:286` |
| [§6.7](../paper/search.tex#L761) | [`Flow.bill_branch`](../WLMI/Flow/FlowRate.lean#L421) | `WLMI/Flow/FlowRate.lean:421` |
| [§6.7](../paper/search.tex#L773) | [`Flow.rate`](../WLMI/Flow/FlowRate.lean#L359) | `WLMI/Flow/FlowRate.lean:359` |
| [§6.7](../paper/search.tex#L781) | [`Flow.Shape.bound`](../WLMI/Flow/FlowLimit.lean#L414) | `WLMI/Flow/FlowLimit.lean:414` |
| [§6.8](../paper/search.tex#L814) | [`Menu.program_ok`](../WLMI/Blocking/MenuPhase.lean#L65) | `WLMI/Blocking/MenuPhase.lean:65` |
| [§6.8](../paper/search.tex#L828) | [`Copanel.publish_ok`](../WLMI/Scaling/WarmPublish.lean#L174) | `WLMI/Scaling/WarmPublish.lean:174` |

## 7 From tensor identities to costed matrix algorithms

| Paper | Lean declaration | Source file |
|---|---|---|
| [§7.1](../paper/products.tex#L33) | [`OAI.LinearAlgebra.MatrixExponent.Integral.witness`](../OAI/LinearAlgebra/MatrixExponent/Integral/UpperBound.lean#L307) | `OAI/LinearAlgebra/MatrixExponent/Integral/UpperBound.lean:307` |
| [§7.1](../paper/products.tex#L58) | [`MM.seed`](../WLMI/Algebra/Seed.lean#L18) | `WLMI/Algebra/Seed.lean:18` |
| [§7.1](../paper/products.tex#L59) | [`MM.shapes`](../WLMI/Algebra/DelayShapes.lean#L71) | `WLMI/Algebra/DelayShapes.lean:71` |
| [§7.1](../paper/products.tex#L59) | [`Spine.supply`](../WLMI/Delay/SpineOpen.lean#L25) | `WLMI/Delay/SpineOpen.lean:25` |
| [§7.1](../paper/products.tex#L59) | [`MM.Family.ofScale`](../WLMI/Algebra/DelayShapes.lean#L39) | `WLMI/Algebra/DelayShapes.lean:39` |
| [§7.1](../paper/products.tex#L113) | [`Gauss.sweep_full`](../WLMI/Algebra/Sweep.lean#L303) | `WLMI/Algebra/Sweep.lean:303` |
| [§7.1](../paper/products.tex#L113) | [`Gauss.eliminate`](../WLMI/Algebra/Inverse.lean#L304) | `WLMI/Algebra/Inverse.lean:304` |
| [§7.2](../paper/products.tex#L137) | [`Design.generated_products`](../WLMI/Products/SemiUniform.lean#L218) | `WLMI/Products/SemiUniform.lean:218` |
| [§7.2](../paper/products.tex#L138) | [`Weave.JointFast`](../WLMI/Tensors/ProductInterface.lean#L181) | `WLMI/Tensors/ProductInterface.lean:181` |
| [§7.3](../paper/products.tex#L200) | [`Design.Efficient.kr`](../WLMI/Circuits/UniformStep.lean#L145) | `WLMI/Circuits/UniformStep.lean:145` |
| [§7.3](../paper/products.tex#L200) | [`Design.repeat_step`](../WLMI/Circuits/LocalChange.lean#L147) | `WLMI/Circuits/LocalChange.lean:147` |
| [§7.3](../paper/products.tex#L275) | [`Design.arrow_split`](../WLMI/Circuits/FamilyWave.lean#L67) | `WLMI/Circuits/FamilyWave.lean:67` |
| [§7.4](../paper/products.tex#L292) | [`Design.Cycle.schedule`](../WLMI/Circuits/FamilyReuse.lean#L179) | `WLMI/Circuits/FamilyReuse.lean:179` |
| [§7.5](../paper/products.tex#L475) | [`Design.Primer.supply`](../WLMI/Circuits/CapsuleBound.lean#L196) | `WLMI/Circuits/CapsuleBound.lean:196` |
| [§7.5](../paper/products.tex#L494) | [`Design.tune`](../WLMI/Circuits/CapsuleBound.lean#L325) | `WLMI/Circuits/CapsuleBound.lean:325` |
| [§7.6](../paper/products.tex#L536) | [`Design.Auditor.code`](../WLMI/Circuits/AuditValid.lean#L304) | `WLMI/Circuits/AuditValid.lean:304` |
| [§7.6](../paper/products.tex#L536) | [`Design.Expr.lock`](../WLMI/Circuits/SlotSeal.lean#L135) | `WLMI/Circuits/SlotSeal.lean:135` |
| [§7.6](../paper/products.tex#L536) | [`Design.Capsule.builder`](../WLMI/Circuits/CapsuleBound.lean#L495) | `WLMI/Circuits/CapsuleBound.lean:495` |
| [§7.7](../paper/products.tex#L587) | [`Design.Power.tasksMeter`](../WLMI/Products/ArrayDot.lean#L55) | `WLMI/Products/ArrayDot.lean:55` |
| [§7.7](../paper/products.tex#L589) | [`Design.Power.tasksCode`](../WLMI/Products/ArrayDot.lean#L73) | `WLMI/Products/ArrayDot.lean:73` |
| [§7.7](../paper/products.tex#L594) | [`Design.Factory.price_bound`](../WLMI/Products/SemiUniform.lean#L177) | `WLMI/Products/SemiUniform.lean:177` |
| [§7.7](../paper/products.tex#L595) | [`Setup.Offer.catalog`](../WLMI/Generator/StageGrant.lean#L85) | `WLMI/Generator/StageGrant.lean:85` |

## 8 A bounded trial over an arbitrary field

| Paper | Lean declaration | Source file |
|---|---|---|
| [§8.1](../paper/field.tex#L22) | [`Flag.drawCode`](../WLMI/Pairs/Radix.lean#L122) | `WLMI/Pairs/Radix.lean:122` |
| [§8.1](../paper/field.tex#L36) | [`LV.Usually.fiber`](../WLMI/Random/Shared.lean#L415) | `WLMI/Random/Shared.lean:415` |
| [§8.1](../paper/field.tex#L36) | [`LV.Jet.Gives.link`](../WLMI/Random/JetFold.lean#L78) | `WLMI/Random/JetFold.lean:78` |
| [§8.1](../paper/field.tex#L100) | [`Flag.shield_event`](../WLMI/Pairs/Bonds.lean#L193) | `WLMI/Pairs/Bonds.lean:193` |
| [§8.1](../paper/field.tex#L101) | [`Flag.reliable`](../WLMI/Pairs/Touch.lean#L401) | `WLMI/Pairs/Touch.lean:401` |
| [§8.1](../paper/field.tex#L107) | [`Flag.Protect.transport`](../WLMI/Pairs/Bonds.lean#L177) | `WLMI/Pairs/Bonds.lean:177` |
| [§8.2](../paper/field.tex#L152) | [`Height.Local.wideCall_ok`](../WLMI/Height/DropWide.lean#L33) | `WLMI/Height/DropWide.lean:33` |
| [§8.2](../paper/field.tex#L152) | [`Height.Local.wideCall_cost`](../WLMI/Height/DropWide.lean#L26) | `WLMI/Height/DropWide.lean:26` |
| [§8.2](../paper/field.tex#L154) | [`Height.Local.denseCall_ok`](../WLMI/Height/DropDense.lean#L215) | `WLMI/Height/DropDense.lean:215` |
| [§8.2](../paper/field.tex#L154) | [`Height.Local.denseCall_cost`](../WLMI/Height/DropDense.lean#L182) | `WLMI/Height/DropDense.lean:182` |
| [§8.2](../paper/field.tex#L186) | [`Flag.Tiers.digit_fail`](../WLMI/Weights/TiersStep.lean#L118) | `WLMI/Weights/TiersStep.lean:118` |
| [§8.2](../paper/field.tex#L186) | [`Skin.Local.digit_fail`](../WLMI/Recursion/LocalTime.lean#L242) | `WLMI/Recursion/LocalTime.lean:242` |
| [§8.2](../paper/field.tex#L186) | [`Skin.Long.Scale.survey`](../WLMI/Recursion/LongRisk.lean#L317) | `WLMI/Recursion/LongRisk.lean:317` |
| [§8.2](../paper/field.tex#L187) | [`Skin.Long.Scale.digit`](../WLMI/Recursion/LongRisk.lean#L334) | `WLMI/Recursion/LongRisk.lean:334` |
| [§8.2](../paper/field.tex#L230) | [`Skin.Split.twice_ok`](../WLMI/Recursion/SkinTools.lean#L175) | `WLMI/Recursion/SkinTools.lean:175` |
| [§8.2](../paper/field.tex#L236) | [`Epilogue.Resources.uniform_candidate`](../WLMI/Trials/OuterCandidate.lean#L205) | `WLMI/Trials/OuterCandidate.lean:205` |
| [§8.2](../paper/field.tex#L237) | [`Epilogue.half`](../WLMI/Trials/OuterCandidate.lean#L71) | `WLMI/Trials/OuterCandidate.lean:71` |
| [§8.3](../paper/field.tex#L253) | [`Uniform.nudgeCode`](../WLMI/Extension/Separation.lean#L35) | `WLMI/Extension/Separation.lean:35` |
| [§8.3](../paper/field.tex#L274) | [`Uniform.adjustCode`](../WLMI/Extension/RollTrial.lean#L216) | `WLMI/Extension/RollTrial.lean:216` |
| [§8.3](../paper/field.tex#L315) | [`Uniform.sealEquiv`](../WLMI/Extension/Seal.lean#L38) | `WLMI/Extension/Seal.lean:38` |
| [§8.3](../paper/field.tex#L329) | [`Uniform.many_guides`](../WLMI/Extension/GuideGates.lean#L159) | `WLMI/Extension/GuideGates.lean:159` |
| [§8.3](../paper/field.tex#L329) | [`Uniform.enough_tickets`](../WLMI/Extension/GuideGates.lean#L271) | `WLMI/Extension/GuideGates.lean:271` |
| [§8.3](../paper/field.tex#L329) | [`Uniform.generator`](../WLMI/Extension/GuideGates.lean#L342) | `WLMI/Extension/GuideGates.lean:342` |
| [§8.4](../paper/field.tex#L398) | [`Model.Cmd.thread_run`](../WLMI/Extension/ThreadTime.lean#L219) | `WLMI/Extension/ThreadTime.lean:219` |
| [§8.4](../paper/field.tex#L398) | [`Model.Cmd.uniform_run`](../WLMI/Language/Toll.lean#L91) | `WLMI/Language/Toll.lean:91` |
| [§8.4](../paper/field.tex#L403) | [`Uniform.shell`](../WLMI/Extension/RollTrial.lean#L30) | `WLMI/Extension/RollTrial.lean:30` |
| [§8.4](../paper/field.tex#L407) | [`Uniform.roll_paired`](../WLMI/Extension/RollTrial.lean#L415) | `WLMI/Extension/RollTrial.lean:415` |
| [§8.4](../paper/field.tex#L421) | [`Uniform.roll_embedded`](../WLMI/Extension/RollTrial.lean#L465) | `WLMI/Extension/RollTrial.lean:465` |
| [§8.5](../paper/field.tex#L464) | [`Dummy.Hits`](../WLMI/Trials/DummyCount.lean#L33) | `WLMI/Trials/DummyCount.lean:33` |
| [§8.5](../paper/field.tex#L471) | [`Uniform.single_success`](../WLMI/Trials/Single.lean#L153) | `WLMI/Trials/Single.lean:153` |
| [§8.5](../paper/field.tex#L478) | [`Uniform.both_safe`](../WLMI/Trials/SharedGoals.lean#L21) | `WLMI/Trials/SharedGoals.lean:21` |
| [§8.5](../paper/field.tex#L478) | [`Uniform.both_success`](../WLMI/Trials/SharedGoals.lean#L57) | `WLMI/Trials/SharedGoals.lean:57` |
| [§8.5](../paper/field.tex#L479) | [`Epilogue.Resources.oneBound`](../WLMI/Trials/RetryBound.lean#L109) | `WLMI/Trials/RetryBound.lean:109` |

## 9 Removing restrictions on the aspect ratio

| Paper | Lean declaration | Source file |
|---|---|---|
| [§9.1](../paper/aspect.tex#L26) | [`Reduce.core_size`](../WLMI/Reduction/Gate.lean#L372) | `WLMI/Reduction/Gate.lean:372` |
| [§9.1](../paper/aspect.tex#L27) | [`Reduce.core_covers`](../WLMI/Reduction/Gate.lean#L390) | `WLMI/Reduction/Gate.lean:390` |
| [§9.1](../paper/aspect.tex#L58) | [`Reduce.certifyCode`](../WLMI/Reduction/Wide.lean#L40) | `WLMI/Reduction/Wide.lean:40` |
| [§9.2](../paper/aspect.tex#L97) | [`Reduce.Elim.history`](../WLMI/Reduction/Layout.lean#L98) | `WLMI/Reduction/Layout.lean:98` |
| [§9.2](../paper/aspect.tex#L128) | [`Reduce.aggregateCode`](../WLMI/Reduction/Aggregate.lean#L79) | `WLMI/Reduction/Aggregate.lean:79` |
| [§9.2](../paper/aspect.tex#L128) | [`Reduce.wide_time`](../WLMI/Reduction/Wide.lean#L262) | `WLMI/Reduction/Wide.lean:262` |
| [§9.2](../paper/aspect.tex#L128) | [`Reduce.trial_ok`](../WLMI/Reduction/Wide.lean#L301) | `WLMI/Reduction/Wide.lean:301` |
| [§9.3](../paper/aspect.tex#L142) | [`Tall.liftAnswer`](../WLMI/Reduction/TallRate.lean#L205) | `WLMI/Reduction/TallRate.lean:205` |

## 10 Repetition, uniform generation and the main bound

| Paper | Lean declaration | Source file |
|---|---|---|
| [§10.1](../paper/assembly.tex#L31) | [`LV.cutoff_exact`](../WLMI/Random/Runtime.lean#L292) | `WLMI/Random/Runtime.lean:292` |
| [§10.1](../paper/assembly.tex#L66) | [`Epilogue.Resources.enough`](../WLMI/Trials/Universal.lean#L70) | `WLMI/Trials/Universal.lean:70` |
| [§10.2](../paper/assembly.tex#L119) | [`Setup.Start.setup_ok`](../WLMI/Generator/SetupStart.lean#L531) | `WLMI/Generator/SetupStart.lean:531` |
| [§10.2](../paper/assembly.tex#L130) | [`Setup.Ix.degree`](../WLMI/Generator/StageTrials.lean#L51) | `WLMI/Generator/StageTrials.lean:51` |
| [§10.2](../paper/assembly.tex#L151) | [`Setup.Makes.halves`](../WLMI/Generator/Linear/StageHalves.lean#L475) | `WLMI/Generator/Linear/StageHalves.lean:475` |
| [§10.2](../paper/assembly.tex#L169) | [`Setup.Request.widths`](../WLMI/Generator/StageEntry.lean#L65) | `WLMI/Generator/StageEntry.lean:65` |
| [§10.2](../paper/assembly.tex#L175) | [`Setup.Offer.catalog`](../WLMI/Generator/StageGrant.lean#L85) | `WLMI/Generator/StageGrant.lean:85` |
| [§10.2](../paper/assembly.tex#L185) | [`Setup.Request.package`](../WLMI/Generator/StageEntry.lean#L123) | `WLMI/Generator/StageEntry.lean:123` |
| [§10.2](../paper/assembly.tex#L186) | [`Setup.Request.candidate`](../WLMI/Generator/StageEntry.lean#L140) | `WLMI/Generator/StageEntry.lean:140` |
| [§10.2](../paper/assembly.tex#L186) | [`Setup.Request.all`](../WLMI/Generator/StageDimensions.lean#L47) | `WLMI/Generator/StageDimensions.lean:47` |
| [§10.2](../paper/assembly.tex#L188) | [`Setup.prepared`](../WLMI/Prepared.lean#L42) | `WLMI/Prepared.lean:42` |
| [§10.3](../paper/assembly.tex#L213) | [`Scalar.restrict_input`](../WLMI/Transfer/FiniteScalars.lean#L16) | `WLMI/Transfer/FiniteScalars.lean:16` |
| [§10.3](../paper/assembly.tex#L213) | [`WLMI.solution`](../WLMI/FullRun.lean#L17) | `WLMI/FullRun.lean:17` |
| [§10.3](../paper/assembly.tex#L233) | [`WLMI.uniform`](../WLMI.lean#L145) | `WLMI.lean:145` |

## 11 Polynomial bit length on rational inputs

The joint theorem [`WLMI.uniform_rational`](../WLMI.lean) bounds bit lengths on every rational run. The links below identify the size estimates used in the proof. The [binary simulation](../paper/binary.tex) deriving polynomial bit time is a separate argument in the paper.

| Paper | Lean declaration | Source file |
|---|---|---|
| [§11.2](../paper/rational.tex#L73) | [`Uniform.BinaryWords.separate`](../WLMI/Extension/BinaryWords.lean#L86) | `WLMI/Extension/BinaryWords.lean:86` |
| [§11.2](../paper/rational.tex#L103) | [`Uniform.Equation.irreducible`](../WLMI/Extension/Eisenstein.lean#L68) | `WLMI/Extension/Eisenstein.lean:68` |
| [§11.2](../paper/rational.tex#L103) | [`Uniform.Equation.adjusted_bound`](../WLMI/Extension/Eisenstein.lean#L80) | `WLMI/Extension/Eisenstein.lean:80` |
| [§11.2](../paper/rational.tex#L104) | [`Uniform.Equation.has_basis`](../WLMI/Extension/Eisenstein.lean#L87) | `WLMI/Extension/Eisenstein.lean:87` |
| [§11.2](../paper/rational.tex#L118) | [`Height.Table.decode`](../WLMI/Height/Decode.lean#L100) | `WLMI/Height/Decode.lean:100` |
| [§11.2](../paper/rational.tex#L140) | [`Uniform.Rational.scalar_components`](../WLMI/Extension/Coordinates.lean#L137) | `WLMI/Extension/Coordinates.lean:137` |
| [§11.2](../paper/rational.tex#L141) | [`Uniform.Rational.elimination`](../WLMI/Extension/Coordinates.lean#L149) | `WLMI/Extension/Coordinates.lean:149` |
| [§11.2](../paper/rational.tex#L146) | [`Uniform.Rational.all_formulas`](../WLMI/Extension/AllTapes.lean#L50) | `WLMI/Extension/AllTapes.lean:50` |
| [§11.3](../paper/heights.tex#L17) | [`Height.Coords.shift`](../WLMI/Height/PowerBasis.lean#L54) | `WLMI/Height/PowerBasis.lean:54` |
| [§11.3](../paper/heights.tex#L17) | [`Height.Coords.mul`](../WLMI/Height/PowerBasis.lean#L95) | `WLMI/Height/PowerBasis.lean:95` |
| [§11.3](../paper/heights.tex#L18) | [`Height.powerGauge`](../WLMI/Height/PowerBasis.lean#L109) | `WLMI/Height/PowerBasis.lean:109` |
| [§11.3](../paper/heights.tex#L34) | [`Height.Gauge.det`](../WLMI/Height/Frames.lean#L157) | `WLMI/Height/Frames.lean:157` |
| [§11.3](../paper/heights.tex#L35) | [`Height.Table.frame`](../WLMI/Height/Frames.lean#L163) | `WLMI/Height/Frames.lean:163` |
| [§11.3](../paper/heights.tex#L82) | [`Height.Frame.select`](../WLMI/Height/Frames.lean#L82) | `WLMI/Height/Frames.lean:82` |
| [§11.3](../paper/heights.tex#L82) | [`Height.Frame.relabel`](../WLMI/Height/Frames.lean#L87) | `WLMI/Height/Frames.lean:87` |
| [§11.3](../paper/heights.tex#L83) | [`Height.Frame.row`](../WLMI/Height/Frames.lean#L96) | `WLMI/Height/Frames.lean:96` |
| [§11.3](../paper/heights.tex#L83) | [`Height.Frame.cut`](../WLMI/Height/Frames.lean#L103) | `WLMI/Height/Frames.lean:103` |
| [§11.3](../paper/heights.tex#L83) | [`Height.Frame.mix`](../WLMI/Height/Projection.lean#L67) | `WLMI/Height/Projection.lean:67` |
| [§11.3](../paper/heights.tex#L83) | [`Height.Frame.project`](../WLMI/Height/Projection.lean#L104) | `WLMI/Height/Projection.lean:104` |
| [§11.3](../paper/heights.tex#L84) | [`Height.Frame.mixedEntries`](../WLMI/Height/Projection.lean#L80) | `WLMI/Height/Projection.lean:80` |
| [§11.3](../paper/heights.tex#L84) | [`Height.Frame.entries`](../WLMI/Height/Frames.lean#L113) | `WLMI/Height/Frames.lean:113` |
| [§11.3](../paper/heights.tex#L86) | [`Height.rational_frame`](../WLMI/Height/Frames.lean#L60) | `WLMI/Height/Frames.lean:60` |
| [§11.3](../paper/heights.tex#L87) | [`Height.rational_table`](../WLMI/Height/Frames.lean#L63) | `WLMI/Height/Frames.lean:63` |
| [§11.3](../paper/heights.tex#L118) | [`Height.Frame.panelRow`](../WLMI/Height/Factors.lean#L38) | `WLMI/Height/Factors.lean:38` |
| [§11.3](../paper/heights.tex#L118) | [`Height.leftUpper`](../WLMI/Height/Factors.lean#L68) | `WLMI/Height/Factors.lean:68` |
| [§11.3](../paper/heights.tex#L119) | [`Height.Frame.factors`](../WLMI/Height/Factors.lean#L105) | `WLMI/Height/Factors.lean:105` |
| [§11.3](../paper/heights.tex#L119) | [`Height.Frame.withId`](../WLMI/Height/Factors.lean#L45) | `WLMI/Height/Factors.lean:45` |
| [§11.3](../paper/heights.tex#L120) | [`Skin.BasisFor.cut`](../WLMI/Pairs/BoardRate.lean#L238) | `WLMI/Pairs/BoardRate.lean:238` |
| [§11.3](../paper/heights.tex#L125) | [`Gauss.det_test`](../WLMI/Algebra/Inverse.lean#L454) | `WLMI/Algebra/Inverse.lean:454` |
| [§11.3](../paper/heights.tex#L126) | [`Flag.invCode`](../WLMI/Pairs/Plane.lean#L196) | `WLMI/Pairs/Plane.lean:196` |
| [§11.3](../paper/heights.tex#L136) | [`Height.Local.complete_iff`](../WLMI/Height/DropDense.lean#L62) | `WLMI/Height/DropDense.lean:62` |
| [§11.3](../paper/heights.tex#L144) | [`Height.Test.image_inv`](../WLMI/Height/Test.lean#L44) | `WLMI/Height/Test.lean:44` |
| [§11.3](../paper/heights.tex#L145) | [`Height.Test.pair_rank`](../WLMI/Height/GuardPair.lean#L18) | `WLMI/Height/GuardPair.lean:18` |
| [§11.3](../paper/heights.tex#L169) | [`Skin.BasisFor.major`](../WLMI/Pairs/BoardRate.lean#L160) | `WLMI/Pairs/BoardRate.lean:160` |
| [§11.3](../paper/heights.tex#L178) | [`Skin.Board.Respect.trim_ok`](../WLMI/Pairs/BoardRate.lean#L325) | `WLMI/Pairs/BoardRate.lean:325` |
| [§11.3](../paper/heights.tex#L185) | [`Height.WideGate.test`](../WLMI/Height/Guards.lean#L71) | `WLMI/Height/Guards.lean:71` |
| [§11.3](../paper/heights.tex#L186) | [`Height.kit_selects`](../WLMI/Height/Guards.lean#L67) | `WLMI/Height/Guards.lean:67` |
| [§11.3](../paper/heights.tex#L188) | [`Height.initialGate`](../WLMI/Height/Protected.lean#L20) | `WLMI/Height/Protected.lean:20` |
| [§11.3](../paper/heights.tex#L189) | [`Height.denseProjection`](../WLMI/Height/Protected.lean#L26) | `WLMI/Height/Protected.lean:26` |
| [§11.3](../paper/heights.tex#L189) | [`Height.wideProjection`](../WLMI/Height/Protected.lean#L38) | `WLMI/Height/Protected.lean:38` |
| [§11.3](../paper/heights.tex#L190) | [`Height.denseLift`](../WLMI/Height/Protected.lean#L48) | `WLMI/Height/Protected.lean:48` |
| [§11.3](../paper/heights.tex#L190) | [`Height.wideLift`](../WLMI/Height/Protected.lean#L79) | `WLMI/Height/Protected.lean:79` |
| [§11.3](../paper/heights.tex#L190) | [`Height.wideKeep`](../WLMI/Height/Protected.lean#L113) | `WLMI/Height/Protected.lean:113` |
| [§11.3](../paper/heights.tex#L209) | [`Height.Letters.radix`](../WLMI/Height/Sampling.lean#L61) | `WLMI/Height/Sampling.lean:61` |
| [§11.3](../paper/heights.tex#L209) | [`Height.Letters.subsetPowers`](../WLMI/Height/Sampling.lean#L69) | `WLMI/Height/Sampling.lean:69` |
| [§11.3](../paper/heights.tex#L210) | [`Height.Letters.rootPowers`](../WLMI/Height/Sampling.lean#L77) | `WLMI/Height/Sampling.lean:77` |
| [§11.3](../paper/heights.tex#L256) | [`Height.Lineage.bound`](../WLMI/Height/Lineage.lean#L62) | `WLMI/Height/Lineage.lean:62` |
| [§11.3](../paper/heights.tex#L257) | [`Height.PackOK.startAll`](../WLMI/Height/TotalStart.lean#L43) | `WLMI/Height/TotalStart.lean:43` |
| [§11.3](../paper/heights.tex#L258) | [`Height.Local.projectionSafe`](../WLMI/Height/DropDense.lean#L258) | `WLMI/Height/DropDense.lean:258` |
| [§11.3](../paper/heights.tex#L259) | [`Height.Local.denseCall`](../WLMI/Height/DropDense.lean#L179) | `WLMI/Height/DropDense.lean:179` |
| [§11.3](../paper/heights.tex#L260) | [`Height.Local.wideCall`](../WLMI/Height/DropWide.lean#L23) | `WLMI/Height/DropWide.lean:23` |
| [§11.3](../paper/heights.tex#L261) | [`Height.Test.roundW`](../WLMI/Height/Requests.lean#L97) | `WLMI/Height/Requests.lean:97` |
| [§11.3](../paper/heights.tex#L263) | [`Height.Local.note_eq`](../WLMI/Height/DropDense.lean#L123) | `WLMI/Height/DropDense.lean:123` |
| [§11.3](../paper/heights.tex#L266) | [`Height.Local.denseOfferSafe`](../WLMI/Height/DropDense.lean#L270) | `WLMI/Height/DropDense.lean:270` |
| [§11.3](../paper/heights.tex#L266) | [`Height.Test.safe_sendW`](../WLMI/Height/SafeRound.lean#L66) | `WLMI/Height/SafeRound.lean:66` |
| [§11.3](../paper/heights.tex#L268) | [`Height.Local.denseCallSafe`](../WLMI/Height/CallSafety.lean#L31) | `WLMI/Height/CallSafety.lean:31` |
| [§11.3](../paper/heights.tex#L268) | [`Height.Local.wideCallSafe`](../WLMI/Height/CallSafety.lean#L38) | `WLMI/Height/CallSafety.lean:38` |
| [§11.3](../paper/heights.tex#L270) | [`Height.ProgramPath`](../WLMI/Height/Generated.lean#L32) | `WLMI/Height/Generated.lean:32` |
| [§11.3](../paper/heights.tex#L273) | [`Height.ProgramPath.bound`](../WLMI/Height/Generated.lean#L69) | `WLMI/Height/Generated.lean:69` |
| [§11.3](../paper/heights.tex#L274) | [`Height.ProgramPath.padded`](../WLMI/Height/Generated.lean#L94) | `WLMI/Height/Generated.lean:94` |
| [§11.3](../paper/heights.tex#L276) | [`Height.ProgramPath.reduced`](../WLMI/Height/Generated.lean#L130) | `WLMI/Height/Generated.lean:130` |
| [§11.3](../paper/heights.tex#L277) | [`Height.Ticket.compiled`](../WLMI/Height/Generated.lean#L147) | `WLMI/Height/Generated.lean:147` |
| [§11.3](../paper/heights.tex#L283) | [`Height.Origin`](../WLMI/Height/Dispatch.lean#L12) | `WLMI/Height/Dispatch.lean:12` |
| [§11.3](../paper/heights.tex#L283) | [`Height.Origin.submitted`](../WLMI/Height/Layers.lean#L145) | `WLMI/Height/Layers.lean:145` |
| [§11.3](../paper/heights.tex#L285) | [`Height.Origin.dChild`](../WLMI/Height/Dispatch.lean#L42) | `WLMI/Height/Dispatch.lean:42` |
| [§11.3](../paper/heights.tex#L285) | [`Height.Origin.wChild`](../WLMI/Height/Dispatch.lean#L53) | `WLMI/Height/Dispatch.lean:53` |
| [§11.3](../paper/heights.tex#L285) | [`Height.Origin.borrow`](../WLMI/Height/Solver.lean#L135) | `WLMI/Height/Solver.lean:135` |
| [§11.3](../paper/heights.tex#L288) | [`Height.ProgramPath`](../WLMI/Height/Generated.lean#L32) | `WLMI/Height/Generated.lean:32` |
| [§11.3](../paper/heights.tex#L291) | [`Height.Origin.dCombine`](../WLMI/Height/Layers.lean#L107) | `WLMI/Height/Layers.lean:107` |
| [§11.3](../paper/heights.tex#L291) | [`Height.Origin.wCombine`](../WLMI/Height/Layers.lean#L123) | `WLMI/Height/Layers.lean:123` |
| [§11.3](../paper/heights.tex#L293) | [`Height.ProgramPath`](../WLMI/Height/Generated.lean#L32) | `WLMI/Height/Generated.lean:32` |
| [§11.3](../paper/heights.tex#L295) | [`Height.Origin.solve`](../WLMI/Height/Solver.lean#L77) | `WLMI/Height/Solver.lean:77` |
| [§11.3](../paper/heights.tex#L295) | [`Height.Origin.localRun`](../WLMI/Height/Solver.lean#L32) | `WLMI/Height/Solver.lean:32` |
| [§11.3](../paper/heights.tex#L295) | [`Height.Origin.paired`](../WLMI/Height/Solver.lean#L126) | `WLMI/Height/Solver.lean:126` |
| [§11.3](../paper/heights.tex#L296) | [`Height.Origin.dProceed`](../WLMI/Height/Solver.lean#L117) | `WLMI/Height/Solver.lean:117` |
| [§11.3](../paper/heights.tex#L301) | [`Height.Local.denseCall_ok`](../WLMI/Height/DropDense.lean#L215) | `WLMI/Height/DropDense.lean:215` |
| [§11.3](../paper/heights.tex#L301) | [`Height.Local.wideCall_ok`](../WLMI/Height/DropWide.lean#L33) | `WLMI/Height/DropWide.lean:33` |
| [§11.4](../paper/weightbits.tex#L109) | [`ColorHeight.tally_on`](../WLMI/ColorHeight/Count.lean#L83) | `WLMI/ColorHeight/Count.lean:83` |
| [§11.4](../paper/weightbits.tex#L109) | [`ColorHeight.miss_on`](../WLMI/ColorHeight/Miss.lean#L40) | `WLMI/ColorHeight/Miss.lean:40` |
| [§11.4](../paper/weightbits.tex#L150) | [`NumberHeight.clamp_eval`](../WLMI/NumberHeight/Labels.lean#L25) | `WLMI/NumberHeight/Labels.lean:25` |
| [§11.4](../paper/weightbits.tex#L151) | [`Design.NatG.pow`](../WLMI/Circuits/BandWord.lean#L426) | `WLMI/Circuits/BandWord.lean:426` |
| [§11.4](../paper/weightbits.tex#L151) | [`Design.Power.powCode`](../WLMI/Products/AmplifiedMap.lean#L39) | `WLMI/Products/AmplifiedMap.lean:39` |
| [§11.4](../paper/weightbits.tex#L152) | [`Design.Power.partCode`](../WLMI/Products/AmplifiedMap.lean#L58) | `WLMI/Products/AmplifiedMap.lean:58` |
| [§11.4](../paper/weightbits.tex#L154) | [`Design.NatG.pow`](../WLMI/Circuits/BandWord.lean#L426) | `WLMI/Circuits/BandWord.lean:426` |
| [§11.4](../paper/weightbits.tex#L178) | [`Design.Factory`](../WLMI/Products/PriceScaling.lean#L18) | `WLMI/Products/PriceScaling.lean:18` |
| [§11.4](../paper/weightbits.tex#L179) | [`ColorHeight.Controlled`](../WLMI/NumberHeight/Protection.lean#L10) | `WLMI/NumberHeight/Protection.lean:10` |
| [§11.4](../paper/weightbits.tex#L182) | [`NumberHeight.Inspect`](../WLMI/NumberHeight/Inspect.lean#L36) | `WLMI/NumberHeight/Inspect.lean:36` |
| [§11.4](../paper/weightbits.tex#L183) | [`Design.Capsule.builder`](../WLMI/Circuits/CapsuleBound.lean#L495) | `WLMI/Circuits/CapsuleBound.lean:495` |
| [§11.4](../paper/weightbits.tex#L185) | [`Design.expand_local`](../WLMI/Circuits/LocalChange.lean#L42) | `WLMI/Circuits/LocalChange.lean:42` |
| [§11.4](../paper/weightbits.tex#L187) | [`Design.Expr.lock`](../WLMI/Circuits/SlotSeal.lean#L135) | `WLMI/Circuits/SlotSeal.lean:135` |
| [§11.4](../paper/weightbits.tex#L187) | [`Design.Expr.seekStep`](../WLMI/Circuits/SlotSeal.lean#L46) | `WLMI/Circuits/SlotSeal.lean:46` |
| [§11.4](../paper/weightbits.tex#L193) | [`Design.Expr.seek_ok`](../WLMI/Circuits/SlotSeal.lean#L70) | `WLMI/Circuits/SlotSeal.lean:70` |
| [§11.4](../paper/weightbits.tex#L207) | [`Uniform.nudge`](../WLMI/Extension/Separation.lean#L15) | `WLMI/Extension/Separation.lean:15` |
| [§11.4](../paper/weightbits.tex#L215) | [`Uniform.Rational.all_formulas`](../WLMI/Extension/AllTapes.lean#L50) | `WLMI/Extension/AllTapes.lean:50` |
| [§11.4](../paper/weightbits.tex#L255) | [`FormulaBits.all_coefficients`](../WLMI/FormulaBits/Interpolation.lean#L95) | `WLMI/FormulaBits/Interpolation.lean:95` |
| [§11.4](../paper/weightbits.tex#L257) | [`FormulaBits.validation`](../WLMI/FormulaBits/Validation.lean#L66) | `WLMI/FormulaBits/Validation.lean:66` |
| [§11.4](../paper/weightbits.tex#L258) | [`Design.compose`](../WLMI/Circuits/DeckCopies.lean#L345) | `WLMI/Circuits/DeckCopies.lean:345` |
| [§11.4](../paper/weightbits.tex#L274) | [`WeightBits.Common.of_budgets`](../WLMI/WeightBits/Trace.lean#L42) | `WLMI/WeightBits/Trace.lean:42` |
| [§11.4](../paper/weightbits.tex#L274) | [`WeightBits.Trace.common`](../WLMI/WeightBits/Trace.lean#L97) | `WLMI/WeightBits/Trace.lean:97` |
| [§11.4](../paper/weightbits.tex#L275) | [`WeightBits.AtDen.height`](../WLMI/WeightBits/Propagation.lean#L32) | `WLMI/WeightBits/Propagation.lean:32` |
| [§11.4](../paper/weightbits.tex#L276) | [`WeightBits.Integral.atDen`](../WLMI/WeightBits/Prices.lean#L26) | `WLMI/WeightBits/Prices.lean:26` |
| [§11.4](../paper/weightbits.tex#L276) | [`WeightBits.Prices.trace`](../WLMI/WeightBits/Prices.lean#L99) | `WLMI/WeightBits/Prices.lean:99` |
| [§11.4](../paper/weightbits.tex#L277) | [`WeightBits.Prices.height`](../WLMI/WeightBits/Prices.lean#L136) | `WLMI/WeightBits/Prices.lean:136` |
| [§11.4](../paper/weightbits.tex#L278) | [`WeightBits.forest_rates`](../WLMI/WeightBits/Auxiliary.lean#L76) | `WLMI/WeightBits/Auxiliary.lean:76` |
| [§11.4](../paper/weightbits.tex#L278) | [`WeightBits.volume_height`](../WLMI/WeightBits/Auxiliary.lean#L88) | `WLMI/WeightBits/Auxiliary.lean:88` |
| [§11.4](../paper/weightbits.tex#L279) | [`WeightBits.risk_height`](../WLMI/WeightBits/Auxiliary.lean#L52) | `WLMI/WeightBits/Auxiliary.lean:52` |
| [§11.4](../paper/weightbits.tex#L280) | [`WeightBits.risk_zero_height`](../WLMI/WeightBits/Auxiliary.lean#L62) | `WLMI/WeightBits/Auxiliary.lean:62` |
| [§11.4](../paper/weightbits.tex#L284) | [`WeightBits.SetupBits.history`](../WLMI/WeightBits/SetupBits.lean#L17) | `WLMI/WeightBits/SetupBits.lean:17` |
| [§11.4](../paper/weightbits.tex#L288) | [`WeightBits.SetupBits.history_length`](../WLMI/WeightBits/SetupBits.lean#L104) | `WLMI/WeightBits/SetupBits.lean:104` |
| [§11.4](../paper/weightbits.tex#L298) | [`WeightBits.SetupBits.compiler`](../WLMI/WeightBits/SetupBits.lean#L116) | `WLMI/WeightBits/SetupBits.lean:116` |
| [§11.4](../paper/weightbits.tex#L302) | [`Setup.Makes`](../WLMI/Generator/SetupStart.lean#L183) | `WLMI/Generator/SetupStart.lean:183` |
| [§11.4](../paper/weightbits.tex#L304) | [`Setup.Ix.mul`](../WLMI/Generator/SetupCode.lean#L29) | `WLMI/Generator/SetupCode.lean:29` |
| [§11.4](../paper/weightbits.tex#L305) | [`Setup.Ix.pow`](../WLMI/Generator/SetupCode.lean#L53) | `WLMI/Generator/SetupCode.lean:53` |
| [§11.4](../paper/weightbits.tex#L312) | [`Setup.Translate.Preserves`](../WLMI/Generator/Basic/StageCells.lean#L175) | `WLMI/Generator/Basic/StageCells.lean:175` |
| [§11.4](../paper/weightbits.tex#L315) | [`Setup.prepared_polynomial`](../WLMI/SetupHeight/Prepared.lean#L78) | `WLMI/SetupHeight/Prepared.lean:78` |
| [§11.4](../paper/weightbits.tex#L328) | [`WeightBits.Atoms.seen`](../WLMI/WeightBits/Syntax.lean#L123) | `WLMI/WeightBits/Syntax.lean:123` |
| [§11.4](../paper/weightbits.tex#L328) | [`WeightBits.Within.conditions`](../WLMI/WeightBits/Syntax.lean#L247) | `WLMI/WeightBits/Syntax.lean:247` |
| [§11.4](../paper/weightbits.tex#L330) | [`WeightBits.step`](../WLMI/WeightBits/Bridge.lean#L96) | `WLMI/WeightBits/Bridge.lean:96` |
| [§11.4](../paper/weightbits.tex#L331) | [`WeightBits.loaded_good`](../WLMI/WeightBits/Policy.lean#L142) | `WLMI/WeightBits/Policy.lean:142` |
| [§11.4](../paper/weightbits.tex#L335) | [`WeightBits.Execution.compiler`](../WLMI/WeightBits/Execution.lean#L89) | `WLMI/WeightBits/Execution.lean:89` |
| [§11.4](../paper/weightbits.tex#L342) | [`WeightBits.Execution.Bound.scalars`](../WLMI/WeightBits/Execution.lean#L64) | `WLMI/WeightBits/Execution.lean:64` |
| [§11.4](../paper/weightbits.tex#L377) | [`BodyHeight.level_common`](../WLMI/BodyHeight/Layers.lean#L109) | `WLMI/BodyHeight/Layers.lean:109` |
| [§11.4](../paper/weightbits.tex#L385) | [`BodyHeight.prepared_body`](../WLMI/BodyHeight/Uniform.lean#L12) | `WLMI/BodyHeight/Uniform.lean:12` |
| [§11.4](../paper/weightbits.tex#L387) | [`BodyHeight.Segment`](../WLMI/BodyHeight/Segment.lean#L23) | `WLMI/BodyHeight/Segment.lean:23` |
| [§11.4](../paper/weightbits.tex#L392) | [`Flag.powerOfTwo`](../WLMI/Pairs/RepairCost.lean#L70) | `WLMI/Pairs/RepairCost.lean:70` |
| [§11.4](../paper/weightbits.tex#L393) | [`Ball.indexCost`](../WLMI/Weights/Quantile.lean#L292) | `WLMI/Weights/Quantile.lean:292` |
| [§11.4](../paper/weightbits.tex#L395) | [`BodyHeight.lower_scale`](../WLMI/BodyHeight/Builders.lean#L32) | `WLMI/BodyHeight/Builders.lean:32` |
| [§11.4](../paper/weightbits.tex#L395) | [`Design.Power.powCode`](../WLMI/Products/AmplifiedMap.lean#L39) | `WLMI/Products/AmplifiedMap.lean:39` |
| [§11.4](../paper/weightbits.tex#L397) | [`BodyHeight.power_code`](../WLMI/BodyHeight/Index.lean#L41) | `WLMI/BodyHeight/Index.lean:41` |
| [§11.4](../paper/weightbits.tex#L399) | [`Flag.fitter`](../WLMI/Weights/Scales.lean#L115) | `WLMI/Weights/Scales.lean:115` |
| [§11.4](../paper/weightbits.tex#L401) | [`BodyHeight.fit`](../WLMI/BodyHeight/Engine.lean#L100) | `WLMI/BodyHeight/Engine.lean:100` |
| [§11.4](../paper/weightbits.tex#L404) | [`Ball.radiusCode`](../WLMI/Weights/Quantile.lean#L376) | `WLMI/Weights/Quantile.lean:376` |
| [§11.4](../paper/weightbits.tex#L407) | [`BodyHeight.rate`](../WLMI/BodyHeight/Rate.lean#L57) | `WLMI/BodyHeight/Rate.lean:57` |
| [§11.4](../paper/weightbits.tex#L413) | [`BodyHeight.engines`](../WLMI/BodyHeight/Engine.lean#L94) | `WLMI/BodyHeight/Engine.lean:94` |
| [§11.4](../paper/weightbits.tex#L416) | [`Flag.planCode`](../WLMI/Weights/Policy.lean#L67) | `WLMI/Weights/Policy.lean:67` |
| [§11.4](../paper/weightbits.tex#L418) | [`BodyHeight.search`](../WLMI/BodyHeight/Plan.lean#L29) | `WLMI/BodyHeight/Plan.lean:29` |
| [§11.4](../paper/weightbits.tex#L419) | [`Flag.Tiers.Pool.ff`](../WLMI/Weights/TiersStep.lean#L388) | `WLMI/Weights/TiersStep.lean:388` |
| [§11.4](../paper/weightbits.tex#L421) | [`BodyHeight.opening_plan`](../WLMI/BodyHeight/Pricing.lean#L10) | `WLMI/BodyHeight/Pricing.lean:10` |
| [§11.4](../paper/weightbits.tex#L422) | [`Flag.againCode`](../WLMI/Weights/Tiers.lean#L71) | `WLMI/Weights/Tiers.lean:71` |
| [§11.4](../paper/weightbits.tex#L423) | [`BodyHeight.continue_prices`](../WLMI/BodyHeight/Pricing.lean#L53) | `WLMI/BodyHeight/Pricing.lean:53` |
| [§11.4](../paper/weightbits.tex#L423) | [`Flag.lastCodeD`](../WLMI/Weights/Tiers.lean#L47) | `WLMI/Weights/Tiers.lean:47` |
| [§11.4](../paper/weightbits.tex#L424) | [`Flag.undoCode`](../WLMI/Weights/Tiers.lean#L11) | `WLMI/Weights/Tiers.lean:11` |
| [§11.4](../paper/weightbits.tex#L426) | [`BodyHeight.final_prices`](../WLMI/BodyHeight/Pricing.lean#L109) | `WLMI/BodyHeight/Pricing.lean:109` |
| [§11.4](../paper/weightbits.tex#L426) | [`BodyHeight.undo_prices`](../WLMI/BodyHeight/Pricing.lean#L101) | `WLMI/BodyHeight/Pricing.lean:101` |
| [§11.4](../paper/weightbits.tex#L436) | [`BodyHeight.levels_only`](../WLMI/BodyHeight/Polynomial.lean#L27) | `WLMI/BodyHeight/Polynomial.lean:27` |
| [§11.4](../paper/weightbits.tex#L438) | [`BodyHeight.criterion`](../WLMI/BodyHeight/Consequence.lean#L25) | `WLMI/BodyHeight/Consequence.lean:25` |
| [§11.4](../paper/weightbits.tex#L439) | [`BodyHeight.FieldOperands`](../WLMI/BodyHeight/Bounds.lean#L79) | `WLMI/BodyHeight/Bounds.lean:79` |
| [§11.4](../paper/weightbits.tex#L448) | [`ThreadBits.Digits.UnitColumns.transform`](../WLMI/ColorHeight/GuardNormal.lean#L34) | `WLMI/ColorHeight/GuardNormal.lean:34` |
| [§11.4](../paper/weightbits.tex#L452) | [`ThreadBits.Digits.WarmTime.clock`](../WLMI/ColorHeight/TimeWarm.lean#L48) | `WLMI/ColorHeight/TimeWarm.lean:48` |
| [§11.4](../paper/weightbits.tex#L462) | [`ThreadBits.Digits.RealTime.Increases.menu`](../WLMI/ColorHeight/TimeEpoch.lean#L96) | `WLMI/ColorHeight/TimeEpoch.lean:96` |
| [§11.4](../paper/weightbits.tex#L464) | [`ThreadBits.Digits.stockFee_poly`](../WLMI/ColorHeight/EnvelopeMenu.lean#L33) | `WLMI/ColorHeight/EnvelopeMenu.lean:33` |
| [§11.4](../paper/weightbits.tex#L466) | [`ThreadBits.Digits.totalFee_poly`](../WLMI/ColorHeight/EnvelopeMenu.lean#L44) | `WLMI/ColorHeight/EnvelopeMenu.lean:44` |
| [§11.5](../paper/pivotbits.tex#L37) | [`PivotBits.Joint.advance`](../WLMI/PivotBits/Affine.lean#L117) | `WLMI/PivotBits/Affine.lean:117` |
| [§11.5](../paper/pivotbits.tex#L37) | [`PivotBits.bilinear`](../WLMI/PivotBits/Affine.lean#L128) | `WLMI/PivotBits/Affine.lean:128` |
| [§11.5](../paper/pivotbits.tex#L38) | [`PivotBits.product_entry`](../WLMI/PivotBits/Bounds.lean#L18) | `WLMI/PivotBits/Bounds.lean:18` |
| [§11.5](../paper/pivotbits.tex#L53) | [`ProductBits.Fixed.lookup`](../WLMI/ProductBits/Literals.lean#L53) | `WLMI/ProductBits/Literals.lean:53` |
| [§11.5](../paper/pivotbits.tex#L53) | [`ProductBits.Fixed.decode_suffix`](../WLMI/ProductBits/Suffix.lean#L51) | `WLMI/ProductBits/Suffix.lean:51` |
| [§11.5](../paper/pivotbits.tex#L54) | [`ProductBits.Fixed.family`](../WLMI/ProductBits/Products.lean#L51) | `WLMI/ProductBits/Products.lean:51` |
| [§11.5](../paper/pivotbits.tex#L67) | [`ProductBits.signal_height`](../WLMI/ProductBits/Rows.lean#L122) | `WLMI/ProductBits/Rows.lean:122` |
| [§11.5](../paper/pivotbits.tex#L67) | [`ProductBits.during_height`](../WLMI/ProductBits/Chain.lean#L88) | `WLMI/ProductBits/Chain.lean:88` |
| [§11.5](../paper/pivotbits.tex#L68) | [`ProductBits.generated_left`](../WLMI/ProductBits/Products.lean#L20) | `WLMI/ProductBits/Products.lean:20` |
| [§11.5](../paper/pivotbits.tex#L68) | [`ProductBits.generated_right`](../WLMI/ProductBits/Products.lean#L34) | `WLMI/ProductBits/Products.lean:34` |
| [§11.5](../paper/pivotbits.tex#L70) | [`ProductBits.valid_prepared`](../WLMI/ProductBits/Validated.lean#L19) | `WLMI/ProductBits/Validated.lean:19` |
| [§11.5](../paper/pivotbits.tex#L70) | [`ProductBits.validated`](../WLMI/ProductBits/Validated.lean#L77) | `WLMI/ProductBits/Validated.lean:77` |
| [§11.5](../paper/pivotbits.tex#L73) | [`ProductBits.panel_flush`](../WLMI/ProductBits/Validated.lean#L88) | `WLMI/ProductBits/Validated.lean:88` |
| [§11.5](../paper/pivotbits.tex#L100) | [`PivotBits.Trace.frame`](../WLMI/PivotBits/Elementary.lean#L94) | `WLMI/PivotBits/Elementary.lean:94` |
| [§11.5](../paper/pivotbits.tex#L101) | [`PivotBits.Trace.bound`](../WLMI/PivotBits/Bounds.lean#L71) | `WLMI/PivotBits/Bounds.lean:71` |
| [§11.5](../paper/pivotbits.tex#L102) | [`PivotBits.Joint.reduced`](../WLMI/PivotBits/Rational.lean#L35) | `WLMI/PivotBits/Rational.lean:35` |
| [§11.5](../paper/pivotbits.tex#L103) | [`PivotBits.Joint.coefficients`](../WLMI/PivotBits/Rational.lean#L48) | `WLMI/PivotBits/Rational.lean:48` |
| [§11.5](../paper/pivotbits.tex#L141) | [`PivotBits.Sequential.four`](../WLMI/PivotBits/Quadrants.lean#L90) | `WLMI/PivotBits/Quadrants.lean:90` |
| [§11.5](../paper/pivotbits.tex#L141) | [`PivotBits.Local.update`](../WLMI/PivotBits/Quadrants.lean#L100) | `WLMI/PivotBits/Quadrants.lean:100` |
| [§11.5](../paper/pivotbits.tex#L142) | [`PivotBits.Local.part`](../WLMI/PivotBits/Quadrants.lean#L105) | `WLMI/PivotBits/Quadrants.lean:105` |
| [§11.5](../paper/pivotbits.tex#L142) | [`PivotBits.Sequential.bound`](../WLMI/PivotBits/Bounds.lean#L91) | `WLMI/PivotBits/Bounds.lean:91` |
| [§11.5](../paper/pivotbits.tex#L146) | [`PivotBits.power_sweeps`](../WLMI/PivotBits/Actual.lean#L21) | `WLMI/PivotBits/Actual.lean:21` |
| [§11.5](../paper/pivotbits.tex#L146) | [`PivotBits.eliminate_bound`](../WLMI/PivotBits/Actual.lean#L38) | `WLMI/PivotBits/Actual.lean:38` |
| [§11.5](../paper/pivotbits.tex#L155) | [`Copanel.prepare_ok`](../WLMI/Scaling/WarmPass.lean#L138) | `WLMI/Scaling/WarmPass.lean:138` |
| [§11.5](../paper/pivotbits.tex#L179) | [`ThreadBits.Digits.UnitColumns.method`](../WLMI/ColorHeight/GuardNormal.lean#L71) | `WLMI/ColorHeight/GuardNormal.lean:71` |
| [§11.5](../paper/pivotbits.tex#L179) | [`ThreadBits.Digits.Normal.shared`](../WLMI/ColorHeight/GuardShared.lean#L73) | `WLMI/ColorHeight/GuardShared.lean:73` |
| [§11.5](../paper/pivotbits.tex#L238) | [`PivotBits.Near.logical`](../WLMI/PivotBits/Near.lean#L40) | `WLMI/PivotBits/Near.lean:40` |
| [§11.5](../paper/pivotbits.tex#L238) | [`PivotBits.Near.run`](../WLMI/PivotBits/Near.lean#L243) | `WLMI/PivotBits/Near.lean:243` |
| [§11.5](../paper/pivotbits.tex#L242) | [`PivotBits.Near.probe`](../WLMI/PivotBits/Delayed.lean#L57) | `WLMI/PivotBits/Delayed.lean:57` |
| [§11.5](../paper/pivotbits.tex#L242) | [`PivotBits.Near.rational`](../WLMI/PivotBits/Delayed.lean#L79) | `WLMI/PivotBits/Delayed.lean:79` |
| [§11.5](../paper/pivotbits.tex#L249) | [`PivotBits.Near.paired`](../WLMI/PivotBits/ObserveNear.lean#L52) | `WLMI/PivotBits/ObserveNear.lean:52` |
| [§11.5](../paper/pivotbits.tex#L249) | [`PivotBits.Near.single`](../WLMI/PivotBits/ObserveNear.lean#L72) | `WLMI/PivotBits/ObserveNear.lean:72` |
| [§11.5](../paper/pivotbits.tex#L253) | [`PivotBits.Near.sparse_phase`](../WLMI/PivotBits/ObserveSparse.lean#L57) | `WLMI/PivotBits/ObserveSparse.lean:57` |
| [§11.5](../paper/pivotbits.tex#L254) | [`PivotBits.Near.spine_phase`](../WLMI/PivotBits/ObserveSpine.lean#L35) | `WLMI/PivotBits/ObserveSpine.lean:35` |
| [§11.5](../paper/pivotbits.tex#L255) | [`PivotBits.Near.Advance.height`](../WLMI/PivotBits/ObserveNear.lean#L33) | `WLMI/PivotBits/ObserveNear.lean:33` |
| [§11.5](../paper/pivotbits.tex#L292) | [`Bands.group_ok`](../WLMI/Blocking/BandsDeck.lean#L142) | `WLMI/Blocking/BandsDeck.lean:142` |
| [§11.5](../paper/pivotbits.tex#L309) | [`PivotBits.Trees.union`](../WLMI/PivotBits/ObserveTrees.lean#L20) | `WLMI/PivotBits/ObserveTrees.lean:20` |
| [§11.5](../paper/pivotbits.tex#L309) | [`PivotBits.Trees.load`](../WLMI/PivotBits/ObserveTrees.lean#L42) | `WLMI/PivotBits/ObserveTrees.lean:42` |
| [§11.5](../paper/pivotbits.tex#L310) | [`PivotBits.Trees.Leaves.plant`](../WLMI/PivotBits/ObserveTrees.lean#L52) | `WLMI/PivotBits/ObserveTrees.lean:52` |
| [§11.5](../paper/pivotbits.tex#L310) | [`PivotBits.Trees.Leaves.erase`](../WLMI/PivotBits/ObserveTrees.lean#L63) | `WLMI/PivotBits/ObserveTrees.lean:63` |
| [§11.5](../paper/pivotbits.tex#L310) | [`PivotBits.Trees.partial_height`](../WLMI/PivotBits/ObserveTrees.lean#L89) | `WLMI/PivotBits/ObserveTrees.lean:89` |
| [§11.5](../paper/pivotbits.tex#L324) | [`PivotBits.Wide.run`](../WLMI/PivotBits/Wide.lean#L253) | `WLMI/PivotBits/Wide.lean:253` |
| [§11.5](../paper/pivotbits.tex#L325) | [`PivotBits.Wide.Accepted.height`](../WLMI/PivotBits/Guard.lean#L153) | `WLMI/PivotBits/Guard.lean:153` |
| [§11.5](../paper/pivotbits.tex#L331) | [`PivotBits.Wide.rational`](../WLMI/PivotBits/Delayed.lean#L108) | `WLMI/PivotBits/Delayed.lean:108` |
| [§11.5](../paper/pivotbits.tex#L334) | [`Panel.permittedCode`](../WLMI/Blocking/PanelExecuted.lean#L189) | `WLMI/Blocking/PanelExecuted.lean:189` |
| [§11.5](../paper/pivotbits.tex#L336) | [`Panel.checkedCode`](../WLMI/Blocking/PanelExecuted.lean#L224) | `WLMI/Blocking/PanelExecuted.lean:224` |
| [§11.5](../paper/pivotbits.tex#L338) | [`Panel.unwind_ok`](../WLMI/Blocking/PanelExecuted.lean#L260) | `WLMI/Blocking/PanelExecuted.lean:260` |
| [§11.5](../paper/pivotbits.tex#L338) | [`Epoch.phase_ok`](../WLMI/Blocking/EpochPhase.lean#L345) | `WLMI/Blocking/EpochPhase.lean:345` |
| [§11.5](../paper/pivotbits.tex#L339) | [`Panel.undo`](../WLMI/Blocking/PanelExecuted.lean#L234) | `WLMI/Blocking/PanelExecuted.lean:234` |
| [§11.5](../paper/pivotbits.tex#L339) | [`Epoch.closeCode`](../WLMI/Blocking/EpochPhase.lean#L255) | `WLMI/Blocking/EpochPhase.lean:255` |
| [§11.5](../paper/pivotbits.tex#L351) | [`PivotBits.Wide.Safe.height`](../WLMI/PivotBits/Observe.lean#L35) | `WLMI/PivotBits/Observe.lean:35` |
| [§11.5](../paper/pivotbits.tex#L351) | [`PivotBits.Wide.undo_safe`](../WLMI/PivotBits/Observe.lean#L99) | `WLMI/PivotBits/Observe.lean:99` |
| [§11.5](../paper/pivotbits.tex#L351) | [`PivotBits.Wide.phase_safe`](../WLMI/PivotBits/ObservePhase.lean#L103) | `WLMI/PivotBits/ObservePhase.lean:103` |
| [§11.5](../paper/pivotbits.tex#L352) | [`PivotBits.Wide.menu_safe`](../WLMI/PivotBits/ObservePhase.lean#L112) | `WLMI/PivotBits/ObservePhase.lean:112` |
| [§11.5](../paper/pivotbits.tex#L354) | [`PivotBits.Wide.rounds_all`](../WLMI/PivotBits/ObserveRounds.lean#L65) | `WLMI/PivotBits/ObserveRounds.lean:65` |
| [§11.5](../paper/pivotbits.tex#L354) | [`PivotBits.Wide.heights`](../WLMI/PivotBits/ObserveRounds.lean#L70) | `WLMI/PivotBits/ObserveRounds.lean:70` |
| [§11.5](../paper/pivotbits.tex#L359) | [`ThreadBits.EpochChecks.pipe`](../WLMI/ThreadBits/EpochPipe.lean#L43) | `WLMI/ThreadBits/EpochPipe.lean:43` |
| [§11.5](../paper/pivotbits.tex#L360) | [`ThreadBits.EpochChecks.MenuReady.run`](../WLMI/ThreadBits/EpochMenu.lean#L50) | `WLMI/ThreadBits/EpochMenu.lean:50` |
| [§11.5](../paper/pivotbits.tex#L377) | [`PivotBits.Solver.Visited`](../WLMI/PivotBits/FallbackReach.lean#L115) | `WLMI/PivotBits/FallbackReach.lean:115` |
| [§11.5](../paper/pivotbits.tex#L378) | [`PivotBits.Solver.terms`](../WLMI/PivotBits/FallbackStates.lean#L30) | `WLMI/PivotBits/FallbackStates.lean:30` |
| [§11.5](../paper/pivotbits.tex#L378) | [`PivotBits.Solver.deterministic_all`](../WLMI/PivotBits/FallbackReach.lean#L157) | `WLMI/PivotBits/FallbackReach.lean:157` |
| [§11.5](../paper/pivotbits.tex#L388) | [`PivotBits.Solver.certify`](../WLMI/PivotBits/FallbackCert.lean#L60) | `WLMI/PivotBits/FallbackCert.lean:60` |
| [§11.5](../paper/pivotbits.tex#L399) | [`PivotBits.Solver.tests`](../WLMI/PivotBits/FallbackVerify.lean#L38) | `WLMI/PivotBits/FallbackVerify.lean:38` |
| [§11.5](../paper/pivotbits.tex#L400) | [`PivotBits.Solver.audit`](../WLMI/PivotBits/FallbackVerify.lean#L70) | `WLMI/PivotBits/FallbackVerify.lean:70` |
| [§11.5](../paper/pivotbits.tex#L401) | [`PivotBits.Solver.review`](../WLMI/PivotBits/FallbackVerify.lean#L93) | `WLMI/PivotBits/FallbackVerify.lean:93` |
| [§11.5](../paper/pivotbits.tex#L401) | [`PivotBits.Solver.verdict`](../WLMI/PivotBits/Fallback.lean#L19) | `WLMI/PivotBits/Fallback.lean:19` |
| [§11.5](../paper/pivotbits.tex#L408) | [`PivotBits.Solver.pivot_bits`](../WLMI/PivotBits/FallbackReduced.lean#L33) | `WLMI/PivotBits/FallbackReduced.lean:33` |
| [§11.5](../paper/pivotbits.tex#L408) | [`PivotBits.Solver.scan_bits`](../WLMI/PivotBits/FallbackReduced.lean#L54) | `WLMI/PivotBits/FallbackReduced.lean:54` |
| [§11.5](../paper/pivotbits.tex#L409) | [`PivotBits.Solver.test_bits`](../WLMI/PivotBits/FallbackReduced.lean#L43) | `WLMI/PivotBits/FallbackReduced.lean:43` |
| [§11.5](../paper/pivotbits.tex#L422) | [`PivotBits.Stream.bound`](../WLMI/PivotBits/Bounds.lean#L134) | `WLMI/PivotBits/Bounds.lean:134` |
| [§11.5](../paper/pivotbits.tex#L422) | [`PivotBits.masked`](../WLMI/PivotBits/Applications.lean#L42) | `WLMI/PivotBits/Applications.lean:42` |
| [§11.5](../paper/pivotbits.tex#L437) | [`PivotBits.tall_single`](../WLMI/PivotBits/Tall.lean#L63) | `WLMI/PivotBits/Tall.lean:63` |
| [§11.5](../paper/pivotbits.tex#L437) | [`PivotBits.tall_prefix`](../WLMI/PivotBits/Tall.lean#L90) | `WLMI/PivotBits/Tall.lean:90` |
| [§11.6](../paper/binary.tex#L15) | [`Height.Local.wideCall_ok`](../WLMI/Height/DropWide.lean#L33) | `WLMI/Height/DropWide.lean:33` |
| [§11.6](../paper/binary.tex#L16) | [`Height.Local.denseCall_ok`](../WLMI/Height/DropDense.lean#L215) | `WLMI/Height/DropDense.lean:215` |

## 12 Formal verification and scope

The [expanded formulation](../Audit.lean#L12) checks the public arithmetic theorem against the determinant, independence and sum conditions. A [second check](../Audit.lean#L115) extracts the digit bounds on both sides of each primitive from the joint theorem. The [audit guide](audit.md) explains the axiom and dependency checks and the kernel replay. The [boundary tests](../tests/EdgeCases.lean) and [rational regression tests](../tests/RationalCases.lean) cover zero dimensions, signed weights, modified sampling, interruptions and repeated squaring.

| Paper | Lean declaration | Source file |
|---|---|---|
| [§12](../paper/audit.tex#L4) | [`WLMI.uniform_rational`](../WLMI.lean#L120) | `WLMI.lean:120` |
| [§12](../paper/audit.tex#L18) | [`WLMI.uniform`](../WLMI.lean#L145) | `WLMI.lean:145` |
| [§12](../paper/audit.tex#L20) | [`History.inputBits`](../WLMI/History/Inputs.lean#L19) | `WLMI/History/Inputs.lean:19` |
| [§12](../paper/audit.tex#L26) | [`History.BinaryRun`](../WLMI/History/BinaryRun.lean#L12) | `WLMI/History/BinaryRun.lean:12` |
| [§12](../paper/audit.tex#L34) | [`History.BinaryRun.at_event`](../WLMI/History/Numerals.lean#L38) | `WLMI/History/Numerals.lean:38` |
| [§12](../paper/audit.tex#L39) | [`History.observe`](../WLMI/History/Interpreter.lean#L13) | `WLMI/History/Interpreter.lean:13` |
| [§12](../paper/audit.tex#L42) | [`History.erase_observe`](../WLMI/History/Interpreter.lean#L45) | `WLMI/History/Interpreter.lean:45` |
| [§12](../paper/audit.tex#L46) | [`WLMI.uniform_trace`](../WLMI.lean#L81) | `WLMI.lean:81` |
| [§12](../paper/audit.tex#L49) | [`History.localBits`](../WLMI/History/Binary.lean#L59) | `WLMI/History/Binary.lean:59` |
| [§12](../paper/audit.tex#L56) | [`History.BinaryRun.widest`](../WLMI/History/Numerals.lean#L50) | `WLMI/History/Numerals.lean:50` |
| [§12](../paper/audit.tex#L60) | [`History.PolynomialBits`](../WLMI/History/Polynomial.lean#L52) | `WLMI/History/Polynomial.lean:52` |
| [§12](../paper/audit.tex#L61) | [`History.PolynomialBits.total`](../WLMI/History/Total.lean#L17) | `WLMI/History/Total.lean:17` |
| [§12](../paper/audit.tex#L72) | [`FieldHeight.Expression.cleared`](../WLMI/FieldHeight/Expressions.lean#L45) | `WLMI/FieldHeight/Expressions.lean:45` |
| [§12](../paper/audit.tex#L74) | [`FieldHeight.first_path`](../WLMI/FieldHeight/Paths.lean#L32) | `WLMI/FieldHeight/Paths.lean:32` |
| [§12](../paper/audit.tex#L75) | [`FieldHeight.second_path`](../WLMI/FieldHeight/Paths.lean#L38) | `WLMI/FieldHeight/Paths.lean:38` |
| [§12](../paper/audit.tex#L75) | [`FieldHeight.third_path`](../WLMI/FieldHeight/Paths.lean#L51) | `WLMI/FieldHeight/Paths.lean:51` |
| [§12](../paper/audit.tex#L92) | [`History.inputBits`](../WLMI/History/Inputs.lean#L19) | `WLMI/History/Inputs.lean:19` |
| [§12](../paper/audit.tex#L93) | [`FieldHeight.retained_first`](../WLMI/FieldHeight/Retained.lean#L18) | `WLMI/FieldHeight/Retained.lean:18` |
| [§12](../paper/audit.tex#L94) | [`FieldHeight.retained_second`](../WLMI/FieldHeight/Retained.lean#L24) | `WLMI/FieldHeight/Retained.lean:24` |
| [§12](../paper/audit.tex#L94) | [`FieldHeight.retained_third`](../WLMI/FieldHeight/Retained.lean#L31) | `WLMI/FieldHeight/Retained.lean:31` |
| [§12](../paper/audit.tex#L98) | [`FieldHeight.invoke_radix`](../WLMI/FieldHeight/Invoked.lean#L99) | `WLMI/FieldHeight/Invoked.lean:99` |
| [§12](../paper/audit.tex#L98) | [`FieldHeight.invoke_mix`](../WLMI/FieldHeight/Invoked.lean#L112) | `WLMI/FieldHeight/Invoked.lean:112` |
| [§12](../paper/audit.tex#L99) | [`FieldHeight.invoke_roll`](../WLMI/FieldHeight/Invoked.lean#L250) | `WLMI/FieldHeight/Invoked.lean:250` |
| [§12](../paper/audit.tex#L101) | [`FieldHeight.Invoked.both`](../WLMI/FieldHeight/Invoked.lean#L165) | `WLMI/FieldHeight/Invoked.lean:165` |
| [§12](../paper/audit.tex#L103) | [`GateBits.actual`](../WLMI/SetupHeight/GateMachine.lean#L36) | `WLMI/SetupHeight/GateMachine.lean:36` |
| [§12](../paper/audit.tex#L106) | [`GateBits.roll_ready`](../WLMI/SetupHeight/GateRoll.lean#L41) | `WLMI/SetupHeight/GateRoll.lean:41` |
| [§12](../paper/audit.tex#L109) | [`Setup.prepared_sourced`](../WLMI/ThreadBits/PreparedSource.lean#L12) | `WLMI/ThreadBits/PreparedSource.lean:12` |
| [§12](../paper/audit.tex#L111) | [`PivotBits.TraceCheck.deterministic_trace`](../WLMI/PivotBits/TraceOuter.lean#L126) | `WLMI/PivotBits/TraceOuter.lean:126` |
| [§12](../paper/audit.tex#L112) | [`WideBits.wide`](../WLMI/WideBits/Trial.lean#L69) | `WLMI/WideBits/Trial.lean:69` |
| [§12](../paper/audit.tex#L113) | [`Setup.tall_bound`](../WLMI/SetupHeight/TallFinish.lean#L90) | `WLMI/SetupHeight/TallFinish.lean:90` |
| [§12](../paper/audit.tex#L114) | [`TallBits.square_bound`](../WLMI/SetupHeight/TallConnect.lean#L18) | `WLMI/SetupHeight/TallConnect.lean:18` |
| [§12](../paper/audit.tex#L115) | [`Setup.CandidateBound.trials`](../WLMI/SetupHeight/CheckedTrial.lean#L32) | `WLMI/SetupHeight/CheckedTrial.lean:32` |
| [§12](../paper/audit.tex#L120) | [`NumberHeight.Tame.executed`](../WLMI/NumberHeight/Compiled.lean#L55) | `WLMI/NumberHeight/Compiled.lean:55` |
| [§12](../paper/audit.tex#L126) | [`ThreadBits.Indexing.search`](../WLMI/NumberHeight/Formula.lean#L42) | `WLMI/NumberHeight/Formula.lean:42` |
| [§12](../paper/audit.tex#L126) | [`ThreadBits.Indexing.products`](../WLMI/NumberHeight/Programs.lean#L26) | `WLMI/NumberHeight/Programs.lean:26` |
| [§12](../paper/audit.tex#L128) | [`ThreadBits.Indexing.supply`](../WLMI/NumberHeight/Supply.lean#L43) | `WLMI/NumberHeight/Supply.lean:43` |
| [§12](../paper/audit.tex#L134) | [`ThreadBits.Fitting.fitters`](../WLMI/ThreadBits/FitCompiler.lean#L67) | `WLMI/ThreadBits/FitCompiler.lean:67` |
| [§12](../paper/audit.tex#L135) | [`ThreadBits.SparseChecks.Sound.phase`](../WLMI/ThreadBits/SparseRound.lean#L52) | `WLMI/ThreadBits/SparseRound.lean:52` |
| [§12](../paper/audit.tex#L135) | [`ThreadBits.SpineChecks.Sound.phase`](../WLMI/ThreadBits/SpineRound.lean#L54) | `WLMI/ThreadBits/SpineRound.lean:54` |
| [§12](../paper/audit.tex#L138) | [`Weave.CommonProduct.trace`](../WLMI/ColorHeight/Products.lean#L35) | `WLMI/ColorHeight/Products.lean:35` |
| [§12](../paper/audit.tex#L140) | [`ThreadBits.EpochChecks.MenuReady.run`](../WLMI/ThreadBits/EpochMenu.lean#L50) | `WLMI/ThreadBits/EpochMenu.lean:50` |
| [§12](../paper/audit.tex#L141) | [`ThreadBits.Digits.compose`](../WLMI/ColorHeight/EnvelopeLong.lean#L39) | `WLMI/ColorHeight/EnvelopeLong.lean:39` |
| [§12](../paper/audit.tex#L145) | [`ThreadBits.DenseTerms.paired`](../WLMI/ThreadBits/Tower.lean#L43) | `WLMI/ThreadBits/Tower.lean:43` |
| [§12](../paper/audit.tex#L146) | [`ThreadBits.NearTerms.run`](../WLMI/ThreadBits/NearRun.lean#L32) | `WLMI/ThreadBits/NearRun.lean:32` |
| [§12](../paper/audit.tex#L147) | [`ThreadBits.LongTerms.solve`](../WLMI/ThreadBits/LongRun.lean#L28) | `WLMI/ThreadBits/LongRun.lean:28` |
| [§12](../paper/audit.tex#L149) | [`ThreadBits.Sourced.closed`](../WLMI/NumberHeight/Whole.lean#L14) | `WLMI/NumberHeight/Whole.lean:14` |
| [§12](../paper/audit.tex#L150) | [`ThreadBits.ClosedChecks.polynomial`](../WLMI/ThreadBits/RuntimeCandidates.lean#L49) | `WLMI/ThreadBits/RuntimeCandidates.lean:49` |
| [§12](../paper/audit.tex#L153) | [`WLMI.uniform_rational`](../WLMI.lean#L120) | `WLMI.lean:120` |
