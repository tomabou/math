# Lean names in the paper

Begin with [the theorem](../GMP.lean#L70) and [its statement](../GMP/Solver/Main.lean#L19). For numbered lemmas in the mathematical argument use the [referee guide](Referee.md). The [proof navigator](proof-paths.html) follows dependencies between declarations.

The page numbers refer to the [distributed PDF](../paper/paper.pdf). Each TeX line links to the first citation of that name in the article. The other link opens its Lean source. Names shortened in the text are given here in full. For example, the field `freeze` in the schedule specification and the theorem `GMP.Search.freeze` have separate entries.

**Library** and **Field** refer to declarations or fields in the main project. **Test** identifies a supplementary declaration in `Tests/`. These proofs are checked separately and are never imported by `GMP.main`. **Module** links to the file, and **Namespace** to an opening of that namespace. The [file list](#files-cited-by-path) also includes examples cited by path.

日本語で証明を読むときは、[日本語解説](guide-ja.md)と併せてお使いください。ページ番号は英語版 PDF に対応します。TeX の行番号を選ぶと論文中の初出箇所を、Lean の名前を選ぶと対応するソースを開けます。`Test` の行は主定理の証明で使わない追加の検証です。

## Search, batching and the time bound

| Page | TeX line | Lean source | Kind |
| ---: | ---: | --- | --- |
| 49 | [3986](../paper/paper.tex#L3986) | [`GMP.CorrectionExample.discrepancy`](../Tests/Correction.lean#L308) | Test |
| 84 | [6757](../paper/paper.tex#L6757) | [`GMP.Search.Audit.generated`](../GMP/Audit/Sublinear.lean#L48) | Library |
| 111 | [8852](../paper/paper.tex#L8852) | [`GMP.LocalWidth.installed`](../Tests/LocalWidth.lean#L130) | Test |
| 115 | [9164](../paper/paper.tex#L9164) | [`GMP.Days.Observed.sharp`](../Tests/Days.lean#L505) | Test |
| 116 | [9266](../paper/paper.tex#L9266) | [`GMP.LongRun.tight`](../Tests/LongRun.lean#L1292) | Test |
| 116 | [9286](../paper/paper.tex#L9286) | [`GMP.simplified`](../GMP.lean#L110) | Library |
| 117 | [9382](../paper/paper.tex#L9382) | [`GMP.FourStars.CallPath`](../Tests/QuotaRun.lean#L173) | Test |
| 117 | [9384](../paper/paper.tex#L9384) | [`GMP.FourStars.exact_run`](../Tests/QuotaRun.lean#L196) | Test |
| 117 | [9386](../paper/paper.tex#L9386) | [`GMP.FourStars.tally`](../Tests/QuotaTally.lean#L45) | Test |
| 118 | [9399](../paper/paper.tex#L9399) | [`GMP.FourStars.synchronized`](../Tests/QuotaLedger.lean#L163) | Test |

## The statement and the execution rules

| Page | TeX line | Lean source | Kind |
| ---: | ---: | --- | --- |
| 118 | [9409](../paper/paper.tex#L9409) | [`GMP.main`](../GMP.lean#L70) | Library |
| 118 | [9409](../paper/paper.tex#L9409) | [`GMP.MainStatement`](../GMP/Solver/Main.lean#L19) | Library |
| 118 | [9433](../paper/paper.tex#L9433) | [`GMP.Execution.Code.Executes`](../GMP/Execution/Physical.lean#L51) | Library |
| 118 | [9438](../paper/paper.tex#L9438) | [`GMP.Execution.Code.eval`](../GMP/Execution/Code.lean#L54) | Library |
| 118 | [9447](../paper/paper.tex#L9447) | [`GMP.Cycles`](../GMP/Cycles.lean) | Module |
| 118 | [9450](../paper/paper.tex#L9450) | [`GMP.Graph`](../GMP/Graph.lean) | Module |
| 118 | [9451](../paper/paper.tex#L9451) | [`GMP.scalar`](../GMP.lean#L75) | Library |
| 118 | [9457](../paper/paper.tex#L9457) | [`GMP.Execution.Code`](../GMP/Execution/Code.lean#L22) | Library |
| 118 | [9462](../paper/paper.tex#L9462) | [`GMP.Execution.ScalarTerm`](../GMP/Execution/ScalarTerm.lean#L18) | Library |
| 119 | [9491](../paper/paper.tex#L9491) | [`GMP.Execution.Ownership.endpoints`](../GMP/Ownership/Endpoint.lean#L21) | Library |
| 119 | [9503](../paper/paper.tex#L9503) | [`GMP.Cost.Checked`](../GMP/Time/Checked.lean#L64) | Library |
| 119 | [9504](../paper/paper.tex#L9504) | [`GMP.Execution.checked_iff`](../GMP/Execution/Erase.lean#L102) | Library |
| 119 | [9508](../paper/paper.tex#L9508) | [`GMP.primitive_trace`](../GMP.lean#L81) | Library |
| 119 | [9528](../paper/paper.tex#L9528) | [`GMP.Execution.Code.realize`](../GMP/Execution/Scalar.lean#L19) | Library |
| 119 | [9536](../paper/paper.tex#L9536) | [`GMP.Execution.Code.ordered`](../GMP/Execution/Scalar.lean#L138) | Library |
| 119 | [9545](../paper/paper.tex#L9545) | [`GMP.Execution.Code.scalar_spec`](../GMP/Execution/Scalar.lean#L129) | Library |
| 120 | [9554](../paper/paper.tex#L9554) | [`GMP.Execution.Expansion.linear`](../GMP/Execution/Expansion.lean#L95) | Library |
| 120 | [9563](../paper/paper.tex#L9563) | [`GMP.overhead`](../GMP.lean#L92) | Library |
| 120 | [9610](../paper/paper.tex#L9610) | [`GMP.Execution.Table.header`](../GMP/Execution/Header.lean#L22) | Library |
| 120 | [9614](../paper/paper.tex#L9614) | [`GMP.Execution.Table.slotTerm`](../GMP/Execution/Slots.lean#L19) | Library |
| 120 | [9618](../paper/paper.tex#L9618) | [`GMP.Execution.Table.readCells`](../GMP/Execution/Slots.lean#L40) | Library |
| 120 | [9618](../paper/paper.tex#L9618) | [`GMP.Execution.Table.writeCells`](../GMP/Execution/Stores.lean#L62) | Library |
| 120 | [9626](../paper/paper.tex#L9626) | [`GMP.Execution.Table.implement`](../GMP/Execution/Materialize.lean#L39) | Library |
| 121 | [9652](../paper/paper.tex#L9652) | [`GMP.Cost.Sparse.representable`](../GMP/Execution/Backing.lean#L30) | Library |
| 121 | [9662](../paper/paper.tex#L9662) | [`GMP.Execution.Code.executes_iff`](../GMP/Execution/Physical.lean#L95) | Library |
| 121 | [9663](../paper/paper.tex#L9663) | [`GMP.Execution.Code.terminates`](../GMP/Execution/Physical.lean#L100) | Library |

## Checked arithmetic and storage

| Page | TeX line | Lean source | Kind |
| ---: | ---: | --- | --- |
| 121 | [9680](../paper/paper.tex#L9680) | [`GMP.Execution.Code.protect`](../GMP/Execution/Protect.lean#L33) | Library |
| 121 | [9693](../paper/paper.tex#L9693) | [`GMP.Execution.Code.protect_spec`](../GMP/Execution/Protect.lean#L82) | Library |
| 121 | [9707](../paper/paper.tex#L9707) | [`GMP.Execution.Code.buildRows_exact`](../GMP/Execution/Initialize.lean#L73) | Library |
| 122 | [9709](../paper/paper.tex#L9709) | [`GMP.Execution.Code.explicit_spec`](../GMP/Execution/Append.lean#L51) | Library |
| 122 | [9711](../paper/paper.tex#L9711) | [`GMP.Execution.Code.noFill`](../GMP/Execution/Append.lean#L18) | Library |
| 122 | [9712](../paper/paper.tex#L9712) | [`GMP.guarded`](../GMP.lean#L88) | Library |
| 122 | [9717](../paper/paper.tex#L9717) | [`GMP.Execution.Table.implement_protected`](../GMP/Execution/GuardedTable.lean#L70) | Library |
| 122 | [9725](../paper/paper.tex#L9725) | [`GMP.Execution.Direct`](../GMP/Execution/Direct.lean) | Module |
| 122 | [9737](../paper/paper.tex#L9737) | [`GMP.unit_literals`](../GMP.lean#L102) | Library |
| 122 | [9762](../paper/paper.tex#L9762) | [`GMP.Execution.Constants.runs`](../GMP/Constants/Rewrite.lean#L38) | Library |
| 123 | [9791](../paper/paper.tex#L9791) | [`GMP.safe_access`](../GMP.lean#L106) | Library |
| 123 | [9833](../paper/paper.tex#L9833) | [`GMP.Execution.Code.Defined`](../GMP/Execution/Domains.lean#L58) | Library |
| 123 | [9835](../paper/paper.tex#L9835) | [`GMP.Execution.Code.Safe`](../GMP/Bounded/Program.lean#L49) | Library |

## Endpoint reads and the cost of a run

| Page | TeX line | Lean source | Kind |
| ---: | ---: | --- | --- |
| 124 | [9889](../paper/paper.tex#L9889) | [`GMP.Locality.Program`](../GMP/Locality/Program.lean) | Module |
| 124 | [9890](../paper/paper.tex#L9890) | [`GMP.Locality.Guarded`](../GMP/Locality/Guarded.lean) | Module |
| 124 | [9926](../paper/paper.tex#L9926) | [`GMP.Locality.Inputs`](../GMP/Locality/Inputs.lean) | Module |
| 124 | [9927](../paper/paper.tex#L9927) | [`GMP.Locality.AttainArray`](../GMP/Locality/AttainArray.lean) | Module |
| 125 | [9954](../paper/paper.tex#L9954) | [`GMP.sensitive`](../GMP.lean#L129) | Library |
| 125 | [9961](../paper/paper.tex#L9961) | [`GMP.safeguarded`](../GMP.lean#L134) | Library |
| 125 | [9980](../paper/paper.tex#L9980) | [`GMP.Strict.Traversal`](../GMP/Strict/Traversal.lean) | Module |
| 125 | [10008](../paper/paper.tex#L10008) | [`GMP.Execution.Floor.stable`](../Tests/GuardCosts.lean#L184) | Test |
| 125 | [10010](../paper/paper.tex#L10010) | [`GMP.Sharp.tight`](../Tests/Sharp.lean#L70) | Test |
| 125 | [10015](../paper/paper.tex#L10015) | [`GMP.Near.Owners.Window.work`](../GMP/Near/Owners/Generate.lean#L40) | Library |
| 126 | [10066](../paper/paper.tex#L10066) | [`GMP.Crossed.one_crossing`](../Tests/Crossed.lean#L320) | Test |
| 126 | [10068](../paper/paper.tex#L10068) | [`GMP.Crossed.projection_matters`](../Tests/Crossed.lean#L357) | Test |
| 127 | [10131](../paper/paper.tex#L10131) | [`GMP.Compact.exact`](../GMP/Stable/Price.lean#L19) | Library |
| 127 | [10131](../paper/paper.tex#L10131) | [`GMP.Compact.exact_outer`](../GMP/Stable/Price.lean#L49) | Library |

## How the solver is assembled

| Page | TeX line | Lean source | Kind |
| ---: | ---: | --- | --- |
| 127 | [10139](../paper/paper.tex#L10139) | [`GMP.Search.freeze`](../GMP/Search.lean#L50) | Library |
| 127 | [10141](../paper/paper.tex#L10141) | [`GMP.Search.Schedule.Correct.freeze`](../GMP/Time/Search/Methods.lean#L30) | Field |
| 127 | [10141](../paper/paper.tex#L10141) | [`GMP.Search.Schedule.Correct`](../GMP/Time/Search/Methods.lean#L21) | Library |
| 127 | [10146](../paper/paper.tex#L10146) | [`GMP.Search.Roots.chart_active`](../GMP/Time/Search/Roots.lean#L100) | Library |
| 127 | [10147](../paper/paper.tex#L10147) | [`GMP.Tree.setup_spec`](../GMP/Tree.lean#L67) | Library |
| 127 | [10150](../paper/paper.tex#L10150) | [`GMP.Search.Change.RootIds.build_spec`](../GMP/Time/Search/RootIds.lean#L92) | Library |
| 127 | [10153](../paper/paper.tex#L10153) | [`GMP.Panels.Short.Vital`](../GMP/Panels/Short.lean#L37) | Library |
| 127 | [10155](../paper/paper.tex#L10155) | [`GMP.Panels.Board.Possible`](../GMP/Panels/Board.lean#L63) | Library |
| 127 | [10157](../paper/paper.tex#L10157) | [`GMP.Panels.Direction.possible_iff`](../GMP/Panels/Direction/Palette.lean#L247) | Library |
| 127 | [10162](../paper/paper.tex#L10162) | [`GMP.Queries.Digit.System`](../GMP/Queries/Digit/System.lean) | Module |
| 127 | [10165](../paper/paper.tex#L10165) | [`GMP.Queries.Net.Search`](../GMP/Queries/Net/Search.lean) | Module |
| 127 | [10177](../paper/paper.tex#L10177) | [`GMP.Refresh.Frame.swaps`](../GMP/Refresh/Route.lean#L67) | Library |
| 127 | [10178](../paper/paper.tex#L10178) | [`GMP.Panels.FrozenChart.Bag`](../GMP/Panels/Bag.lean#L34) | Library |
| 127 | [10179](../paper/paper.tex#L10179) | [`GMP.Panels.FrozenChart.Bag.regular_K`](../GMP/Refresh/Board.lean#L44) | Library |
| 127 | [10179](../paper/paper.tex#L10179) | [`GMP.Panels.FrozenChart.Bag.lookup_entry`](../GMP/Refresh/Board.lean#L51) | Library |
| 127 | [10181](../paper/paper.tex#L10181) | [`GMP.Panels.FrozenChart.Bag.tree_residual`](../GMP/Refresh/Bridge.lean#L52) | Library |
| 128 | [10183](../paper/paper.tex#L10183) | [`GMP.Four.Scene.Sound.resolve`](../GMP/Four/Resolved.lean#L73) | Library |
| 128 | [10185](../paper/paper.tex#L10185) | [`GMP.Four.Scene.Seal.move`](../GMP/Four/Motion.lean#L79) | Library |
| 128 | [10187](../paper/paper.tex#L10187) | [`GMP.Four.Scene.once`](../GMP/Four/Once.lean#L42) | Library |
| 128 | [10189](../paper/paper.tex#L10189) | [`GMP.Records.directions`](../GMP/Panels/Direction/Geometry.lean#L12) | Library |
| 128 | [10191](../paper/paper.tex#L10191) | [`GMP.Records.short_program`](../GMP/Panels/Direction/Geometry.lean#L16) | Library |
| 128 | [10196](../paper/paper.tex#L10196) | [`GMP.Correction.History`](../GMP/Correction/History.lean) | Module |
| 128 | [10201](../paper/paper.tex#L10201) | [`GMP.Press.two_name_program`](../GMP/Mid/Finish.lean#L55) | Library |
| 128 | [10205](../paper/paper.tex#L10205) | [`GMP.Third.three_name_program`](../GMP.lean#L55) | Library |
| 128 | [10207](../paper/paper.tex#L10207) | [`GMP.Panels.Thick.device`](../GMP/Panels/Thick/Device.lean#L335) | Library |
| 128 | [10211](../paper/paper.tex#L10211) | [`GMP.Capped.table_spec`](../GMP/Capped/Adapter.lean#L54) | Library |
| 128 | [10214](../paper/paper.tex#L10214) | [`GMP.Time.jUnit`](../GMP/Time/Units.lean#L23) | Library |
| 128 | [10215](../paper/paper.tex#L10215) | [`GMP.Time.cap_budget`](../GMP/Time/Caps.lean#L49) | Library |
| 128 | [10218](../paper/paper.tex#L10218) | [`GMP.Capped.count_j3`](../GMP/Capped/Count.lean#L55) | Library |
| 128 | [10219](../paper/paper.tex#L10219) | [`GMP.Capped.split_sum`](../GMP/Capped/Split.lean#L35) | Library |
| 128 | [10220](../paper/paper.tex#L10220) | [`GMP.Capped.away`](../GMP/Capped/Split.lean#L19) | Library |
| 128 | [10226](../paper/paper.tex#L10226) | [`GMP.Sunrise.packed_program`](../GMP/Sunrise/Programs.lean#L21) | Library |
| 128 | [10227](../paper/paper.tex#L10227) | [`GMP.Sunrise.plain_program`](../GMP/Sunrise/Programs.lean#L19) | Library |
| 128 | [10232](../paper/paper.tex#L10232) | [`GMP.Search.U1.correct`](../GMP/Time/Search.lean#L29) | Library |
| 128 | [10235](../paper/paper.tex#L10235) | [`GMP.Search.Ordered.Input.measured`](../GMP/Time/Search/HI.lean#L72) | Library |
| 128 | [10237](../paper/paper.tex#L10237) | [`GMP.Search.Ordered.Input.measured_span`](../GMP/Time/Search/Stop.lean#L76) | Library |
| 128 | [10242](../paper/paper.tex#L10242) | [`GMP.Search.Audit`](../GMP/Audit/Search.lean#L17) | Namespace |
| 128 | [10242](../paper/paper.tex#L10242) | [`GMP.Search.Audit.relations`](../GMP/Audit/Search.lean#L94) | Library |
| 128 | [10243](../paper/paper.tex#L10243) | [`GMP.Search.Audit.relay`](../GMP/Audit/Search.lean#L258) | Library |
| 128 | [10245](../paper/paper.tex#L10245) | [`GMP.Search.Audit.daily`](../GMP/Audit/Search.lean#L217) | Library |
| 128 | [10246](../paper/paper.tex#L10246) | [`GMP.Panels.Shelf.solver_of_clients`](../GMP/Panels/Schedule/Bridge.lean#L70) | Library |
| 128 | [10248](../paper/paper.tex#L10248) | [`GMP.Capped.Laws.tally`](../GMP/Capped.lean#L27) | Library |
| 128 | [10251](../paper/paper.tex#L10251) | [`GMP.Time.Contracts.finalCheck`](../GMP/Time/Contracts.lean#L25) | Field |
| 128 | [10252](../paper/paper.tex#L10252) | [`GMP.Panels.Shelf.assemble`](../GMP/Panels/Schedule/Shelf.lean#L499) | Library |
| 128 | [10255](../paper/paper.tex#L10255) | [`GMP.uniform_solver`](../GMP.lean#L59) | Library |
| 129 | [10258](../paper/paper.tex#L10258) | [`GMP.screened`](../GMP.lean#L64) | Library |
| 129 | [10259](../paper/paper.tex#L10259) | [`GMP.Screen.solve`](../GMP/Screen/Verify.lean#L65) | Library |
| 129 | [10278](../paper/paper.tex#L10278) | [`GMP.Search.City.Sequence`](../Tests/CityProof.lean#L25) | Namespace |
| 129 | [10278](../paper/paper.tex#L10278) | [`GMP.Search.City.Sequence.measured`](../Tests/CityProof.lean#L71) | Test |
| 129 | [10284](../paper/paper.tex#L10284) | [`GMP.Search.Coffer.push`](../GMP/Time/Search/CofferPush.lean#L31) | Library |
| 129 | [10288](../paper/paper.tex#L10288) | [`GMP.Search.City.Sequence.stable`](../Tests/CityPrefix.lean#L73) | Test |

## Executions and stopping tests

| Page | TeX line | Lean source | Kind |
| ---: | ---: | --- | --- |
| 129 | [10295](../paper/paper.tex#L10295) | [`GMP.Screen.compile`](../GMP/Screen/Dispatch.lean#L25) | Library |
| 129 | [10297](../paper/paper.tex#L10297) | [`GMP.Screen.probe`](../GMP/Screen/Dispatch.lean#L32) | Library |
| 129 | [10298](../paper/paper.tex#L10298) | [`GMP.Screen.exact_run`](../GMP/Screen/Dispatch.lean#L58) | Library |
| 129 | [10326](../paper/paper.tex#L10326) | [`GMP.Screen.exact_price`](../GMP/Screen/Exact.lean#L224) | Library |
| 129 | [10327](../paper/paper.tex#L10327) | [`GMP.Screen.observed_price`](../GMP/Screen/Exact.lean#L239) | Library |
| 131 | [10460](../paper/paper.tex#L10460) | [`GMP.observable`](../GMP.lean#L96) | Library |
| 131 | [10462](../paper/paper.tex#L10462) | [`GMP.Shortcut.inspect`](../GMP/Shortcut/Readout.lean#L21) | Library |
| 131 | [10473](../paper/paper.tex#L10473) | [`GMP.Shortcut.complete`](../GMP/Shortcut/Prices.lean#L53) | Library |
| 132 | [10523](../paper/paper.tex#L10523) | [`GMP.Shortcut.exact_price`](../GMP/Shortcut/Formula.lean#L67) | Library |
| 132 | [10556](../paper/paper.tex#L10556) | [`GMP.Compact.wrapper_spec`](../GMP/Compact/Program.lean#L31) | Library |
| 133 | [10574](../paper/paper.tex#L10574) | [`GMP.Compact.probe`](../GMP/Compact/Program.lean#L53) | Library |
| 133 | [10577](../paper/paper.tex#L10577) | [`GMP.Compact.execution`](../GMP/Compact/Program.lean#L58) | Library |
| 133 | [10579](../paper/paper.tex#L10579) | [`GMP.compact`](../GMP.lean#L119) | Library |
| 133 | [10581](../paper/paper.tex#L10581) | [`GMP.Compact.complete`](../GMP/Compact/Certificate.lean#L51) | Library |
| 133 | [10604](../paper/paper.tex#L10604) | [`GMP.Compact.miss_trace`](../GMP/Stable/Miss.lean#L58) | Library |
| 133 | [10605](../paper/paper.tex#L10605) | [`GMP.Compact.resume_trace`](../GMP/Stable/Miss.lean#L96) | Library |
| 133 | [10630](../paper/paper.tex#L10630) | [`GMP.Adaptive.compare_run`](../GMP/Adaptive/Compare.lean#L82) | Library |
| 133 | [10650](../paper/paper.tex#L10650) | [`GMP.adaptive`](../GMP.lean#L124) | Library |
| 133 | [10651](../paper/paper.tex#L10651) | [`GMP.Adaptive.complete`](../GMP/Adaptive/Success.lean#L55) | Library |
| 134 | [10721](../paper/paper.tex#L10721) | [`GMP.Locality.Bounds`](../GMP/Locality/Bounds.lean) | Module |
| 134 | [10736](../paper/paper.tex#L10736) | [`GMP.Batch.maximum`](../GMP/Batch.lean#L66) | Library |

## Files cited by path

These entries retain the file names in the paper. A citation to a test or example file need not name an individual theorem.

| Section | Page | TeX line | Source file |
| ---: | ---: | ---: | --- |
| 1 | 2 | [166](../paper/paper.tex#L166) | [`Tests/RawMatching.lean`](../Tests/RawMatching.lean) |
| 2 | 15 | [1304](../paper/paper.tex#L1304) | [`Tests/Simultaneous.lean`](../Tests/Simultaneous.lean) |
| 9 | 40 | [3247](../paper/paper.tex#L3247) | [`examples/restart.py`](../examples/restart.py) |
| 10 | 49 | [3987](../paper/paper.tex#L3987) | [`Tests/Correction.lean`](../Tests/Correction.lean) |
| 13 | 84 | [6762](../paper/paper.tex#L6762) | [`Tests/RelationWidth.lean`](../Tests/RelationWidth.lean) |
| 14 | 96 | [7712](../paper/paper.tex#L7712) | [`Tests/Address13.lean`](../Tests/Address13.lean) |
| 14 | 108 | [8615](../paper/paper.tex#L8615) | [`Tests/NearSwitch.lean`](../Tests/NearSwitch.lean) |
| 14 | 109 | [8654](../paper/paper.tex#L8654) | [`Tests/NearCapacity.lean`](../Tests/NearCapacity.lean) |
| 14 | 109 | [8657](../paper/paper.tex#L8657) | [`Tests/NearPath.lean`](../Tests/NearPath.lean) |
| 14 | 109 | [8658](../paper/paper.tex#L8658) | [`Tests/NearGrouped.lean`](../Tests/NearGrouped.lean) |
| 14 | 109 | [8665](../paper/paper.tex#L8665) | [`Tests/NearRun.lean`](../Tests/NearRun.lean) |
| 14 | 111 | [8853](../paper/paper.tex#L8853) | [`Tests/LocalWidth.lean`](../Tests/LocalWidth.lean) |
| 15 | 113 | [9001](../paper/paper.tex#L9001) | [`Tests/QuotaPowers.lean`](../Tests/QuotaPowers.lean) |
| 15 | 113 | [9022](../paper/paper.tex#L9022) | [`Tests/ContactSum.lean`](../Tests/ContactSum.lean) |
| 15 | 113 | [9025](../paper/paper.tex#L9025) | [`Tests/SquaredLengths.lean`](../Tests/SquaredLengths.lean) |
| 15 | 115 | [9164](../paper/paper.tex#L9164) | [`Tests/Days.lean`](../Tests/Days.lean) |
| 15 | 116 | [9266](../paper/paper.tex#L9266) | [`Tests/LongRun.lean`](../Tests/LongRun.lean) |
| 15 | 117 | [9337](../paper/paper.tex#L9337) | [`Tests/FourStars.lean`](../Tests/FourStars.lean) |
| 15 | 117 | [9348](../paper/paper.tex#L9348) | [`Tests/Quota.lean`](../Tests/Quota.lean) |
| 15 | 117 | [9384](../paper/paper.tex#L9384) | [`Tests/QuotaRun.lean`](../Tests/QuotaRun.lean) |
| 15 | 117 | [9386](../paper/paper.tex#L9386) | [`Tests/QuotaTally.lean`](../Tests/QuotaTally.lean) |
| 15 | 118 | [9399](../paper/paper.tex#L9399) | [`Tests/QuotaLedger.lean`](../Tests/QuotaLedger.lean) |
| 16 | 118 | [9409](../paper/paper.tex#L9409) | [`GMP.lean`](../GMP.lean) |
| 16 | 120 | [9565](../paper/paper.tex#L9565) | [`Tests/Addresses.lean`](../Tests/Addresses.lean) |
| 16 | 121 | [9631](../paper/paper.tex#L9631) | [`Tests/Rack.lean`](../Tests/Rack.lean) |
| 16 | 121 | [9668](../paper/paper.tex#L9668) | [`Tests/RunTable.lean`](../Tests/RunTable.lean) |
| 16 | 121 | [9673](../paper/paper.tex#L9673) | [`Tests/Span.lean`](../Tests/Span.lean) |
| 16 | 122 | [9726](../paper/paper.tex#L9726) | [`Tests/Direct.lean`](../Tests/Direct.lean) |
| 16 | 122 | [9732](../paper/paper.tex#L9732) | [`Tests/TableCost.lean`](../Tests/TableCost.lean) |
| 16 | 122 | [9770](../paper/paper.tex#L9770) | [`Tests/Constants.lean`](../Tests/Constants.lean) |
| 16 | 123 | [9843](../paper/paper.tex#L9843) | [`Tests/Bounded.lean`](../Tests/Bounded.lean) |
| 16 | 125 | [9948](../paper/paper.tex#L9948) | [`Tests/Nine.lean`](../Tests/Nine.lean) |
| 16 | 125 | [9948](../paper/paper.tex#L9948) | [`Tests/NineSchedule.lean`](../Tests/NineSchedule.lean) |
| 16 | 125 | [9983](../paper/paper.tex#L9983) | [`Tests/GuardedReads.lean`](../Tests/GuardedReads.lean) |
| 16 | 125 | [10007](../paper/paper.tex#L10007) | [`Tests/GuardCosts.lean`](../Tests/GuardCosts.lean) |
| 16 | 125 | [10009](../paper/paper.tex#L10009) | [`Tests/Sharp.lean`](../Tests/Sharp.lean) |
| 16 | 126 | [10021](../paper/paper.tex#L10021) | [`Tests/Owner.lean`](../Tests/Owner.lean) |
| 16 | 126 | [10040](../paper/paper.tex#L10040) | [`Tests/Lookup.lean`](../Tests/Lookup.lean) |
| 16 | 126 | [10042](../paper/paper.tex#L10042) | [`Tests/LookupSetup.lean`](../Tests/LookupSetup.lean) |
| 16 | 126 | [10061](../paper/paper.tex#L10061) | [`examples/crossed.py`](../examples/crossed.py) |
| 16 | 126 | [10064](../paper/paper.tex#L10064) | [`Tests/Crossed.lean`](../Tests/Crossed.lean) |
| 16 | 127 | [10133](../paper/paper.tex#L10133) | [`Tests/Stable.lean`](../Tests/Stable.lean) |
| 16 | 129 | [10279](../paper/paper.tex#L10279) | [`Tests/CityProof.lean`](../Tests/CityProof.lean) |
| 16 | 129 | [10286](../paper/paper.tex#L10286) | [`Tests/CityUpload.lean`](../Tests/CityUpload.lean) |
| 16 | 129 | [10288](../paper/paper.tex#L10288) | [`Tests/CityPrefix.lean`](../Tests/CityPrefix.lean) |
| 16 | 130 | [10346](../paper/paper.tex#L10346) | [`Tests/Profile.lean`](../Tests/Profile.lean) |
| 16 | 130 | [10366](../paper/paper.tex#L10366) | [`examples/two_updates.py`](../examples/two_updates.py) |
| 16 | 130 | [10368](../paper/paper.tex#L10368) | [`Tests/Nineteen.lean`](../Tests/Nineteen.lean) |
| 16 | 130 | [10408](../paper/paper.tex#L10408) | [`Tests/RawUpper.lean`](../Tests/RawUpper.lean) |
| 16 | 130 | [10409](../paper/paper.tex#L10409) | [`Tests/RawScan.lean`](../Tests/RawScan.lean) |
| 16 | 131 | [10483](../paper/paper.tex#L10483) | [`Tests/Stopping.lean`](../Tests/Stopping.lean) |
| 16 | 132 | [10539](../paper/paper.tex#L10539) | [`Tests/VertexNames.lean`](../Tests/VertexNames.lean) |
| 16 | 133 | [10595](../paper/paper.tex#L10595) | [`examples/Simplified.lean`](../examples/Simplified.lean) |
| 16 | 133 | [10597](../paper/paper.tex#L10597) | [`Tests/Cutover.lean`](../Tests/Cutover.lean) |
| 16 | 134 | [10697](../paper/paper.tex#L10697) | [`Tests/Connected.lean`](../Tests/Connected.lean) |
| 16 | 134 | [10706](../paper/paper.tex#L10706) | [`Tests/Adaptive.lean`](../Tests/Adaptive.lean) |
| 16 | 134 | [10729](../paper/paper.tex#L10729) | [`examples/Screen.lean`](../examples/Screen.lean) |
| 16 | 134 | [10730](../paper/paper.tex#L10730) | [`examples/Certified.lean`](../examples/Certified.lean) |
| 16 | 135 | [10762](../paper/paper.tex#L10762) | [`scripts/Exclusions.lean`](../scripts/Exclusions.lean) |
