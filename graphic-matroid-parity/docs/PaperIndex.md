# Lean names in the paper

Begin with [the theorem](../GMP.lean#L70) and [its statement](../GMP/Solver/Main.lean#L19). For numbered lemmas in the mathematical argument use the [referee guide](Referee.md). The [proof navigator](proof-paths.html) follows dependencies between declarations.

The page numbers refer to the [distributed PDF](../paper/paper.pdf). Each TeX line links to the corresponding passage in the body of the paper. The other link opens its Lean source. Names shortened in the text are given here in full. For example, the field `freeze` in the schedule specification and the theorem `GMP.Search.freeze` have separate entries.

**Library** and **Field** refer to declarations or fields in the main project. **Test** identifies a supplementary declaration in `Tests/`. These proofs are checked separately and are never imported by `GMP.main`. **Module** links to the file, and **Namespace** to an opening of that namespace. The [file list](#files-cited-by-path) also includes examples cited by path.

日本語で証明を読むときは、[日本語解説](guide-ja.md)と併せてお使いください。ページ番号は英語版 PDF に対応します。TeX の行番号を選ぶと本文の該当箇所を、Lean の名前を選ぶと対応するソースを開けます。`Test` の行は主定理の証明で使わない追加の検証です。

## Search, batching and the time bound

| Page | TeX line | Lean source | Kind |
| ---: | ---: | --- | --- |
| 49 | [4069](../paper/paper.tex#L4069) | [`GMP.CorrectionExample.discrepancy`](../Tests/Correction.lean#L308) | Test |
| 84 | [6840](../paper/paper.tex#L6840) | [`GMP.Search.Audit.generated`](../GMP/Audit/Sublinear.lean#L48) | Library |
| 111 | [8935](../paper/paper.tex#L8935) | [`GMP.LocalWidth.installed`](../Tests/LocalWidth.lean#L130) | Test |
| 114 | [9247](../paper/paper.tex#L9247) | [`GMP.Days.Observed.sharp`](../Tests/Days.lean#L505) | Test |
| 115 | [9349](../paper/paper.tex#L9349) | [`GMP.LongRun.tight`](../Tests/LongRun.lean#L1292) | Test |
| 116 | [9369](../paper/paper.tex#L9369) | [`GMP.simplified`](../GMP.lean#L110) | Library |
| 117 | [9465](../paper/paper.tex#L9465) | [`GMP.FourStars.CallPath`](../Tests/QuotaRun.lean#L173) | Test |
| 117 | [9467](../paper/paper.tex#L9467) | [`GMP.FourStars.exact_run`](../Tests/QuotaRun.lean#L196) | Test |
| 117 | [9469](../paper/paper.tex#L9469) | [`GMP.FourStars.tally`](../Tests/QuotaTally.lean#L45) | Test |
| 117 | [9482](../paper/paper.tex#L9482) | [`GMP.FourStars.synchronized`](../Tests/QuotaLedger.lean#L163) | Test |

## The statement and the execution rules

| Page | TeX line | Lean source | Kind |
| ---: | ---: | --- | --- |
| 117 | [9492](../paper/paper.tex#L9492) | [`GMP.main`](../GMP.lean#L70) | Library |
| 117 | [9492](../paper/paper.tex#L9492) | [`GMP.MainStatement`](../GMP/Solver/Main.lean#L19) | Library |
| 117 | [9516](../paper/paper.tex#L9516) | [`GMP.Execution.Code.Executes`](../GMP/Execution/Physical.lean#L51) | Library |
| 117 | [9521](../paper/paper.tex#L9521) | [`GMP.Execution.Code.eval`](../GMP/Execution/Code.lean#L54) | Library |
| 118 | [9530](../paper/paper.tex#L9530) | [`GMP.Cycles`](../GMP/Cycles.lean) | Module |
| 118 | [9533](../paper/paper.tex#L9533) | [`GMP.Graph`](../GMP/Graph.lean) | Module |
| 118 | [9534](../paper/paper.tex#L9534) | [`GMP.scalar`](../GMP.lean#L75) | Library |
| 118 | [9540](../paper/paper.tex#L9540) | [`GMP.Execution.Code`](../GMP/Execution/Code.lean#L22) | Library |
| 118 | [9545](../paper/paper.tex#L9545) | [`GMP.Execution.ScalarTerm`](../GMP/Execution/ScalarTerm.lean#L18) | Library |
| 118 | [9574](../paper/paper.tex#L9574) | [`GMP.Execution.Ownership.endpoints`](../GMP/Ownership/Endpoint.lean#L21) | Library |
| 118 | [9586](../paper/paper.tex#L9586) | [`GMP.Cost.Checked`](../GMP/Time/Checked.lean#L64) | Library |
| 118 | [9587](../paper/paper.tex#L9587) | [`GMP.Execution.checked_iff`](../GMP/Execution/Erase.lean#L102) | Library |
| 118 | [9591](../paper/paper.tex#L9591) | [`GMP.primitive_trace`](../GMP.lean#L81) | Library |
| 119 | [9611](../paper/paper.tex#L9611) | [`GMP.Execution.Code.realize`](../GMP/Execution/Scalar.lean#L19) | Library |
| 119 | [9619](../paper/paper.tex#L9619) | [`GMP.Execution.Code.ordered`](../GMP/Execution/Scalar.lean#L138) | Library |
| 119 | [9628](../paper/paper.tex#L9628) | [`GMP.Execution.Code.scalar_spec`](../GMP/Execution/Scalar.lean#L129) | Library |
| 119 | [9637](../paper/paper.tex#L9637) | [`GMP.Execution.Expansion.linear`](../GMP/Execution/Expansion.lean#L95) | Library |
| 119 | [9646](../paper/paper.tex#L9646) | [`GMP.overhead`](../GMP.lean#L92) | Library |
| 120 | [9693](../paper/paper.tex#L9693) | [`GMP.Execution.Table.header`](../GMP/Execution/Header.lean#L22) | Library |
| 120 | [9697](../paper/paper.tex#L9697) | [`GMP.Execution.Table.slotTerm`](../GMP/Execution/Slots.lean#L19) | Library |
| 120 | [9701](../paper/paper.tex#L9701) | [`GMP.Execution.Table.readCells`](../GMP/Execution/Slots.lean#L40) | Library |
| 120 | [9701](../paper/paper.tex#L9701) | [`GMP.Execution.Table.writeCells`](../GMP/Execution/Stores.lean#L62) | Library |
| 120 | [9709](../paper/paper.tex#L9709) | [`GMP.Execution.Table.implement`](../GMP/Execution/Materialize.lean#L39) | Library |
| 120 | [9735](../paper/paper.tex#L9735) | [`GMP.Cost.Sparse.representable`](../GMP/Execution/Backing.lean#L30) | Library |
| 120 | [9745](../paper/paper.tex#L9745) | [`GMP.Execution.Code.executes_iff`](../GMP/Execution/Physical.lean#L95) | Library |
| 120 | [9746](../paper/paper.tex#L9746) | [`GMP.Execution.Code.terminates`](../GMP/Execution/Physical.lean#L100) | Library |

## Checked arithmetic and storage

| Page | TeX line | Lean source | Kind |
| ---: | ---: | --- | --- |
| 121 | [9763](../paper/paper.tex#L9763) | [`GMP.Execution.Code.protect`](../GMP/Execution/Protect.lean#L33) | Library |
| 121 | [9776](../paper/paper.tex#L9776) | [`GMP.Execution.Code.protect_spec`](../GMP/Execution/Protect.lean#L82) | Library |
| 121 | [9790](../paper/paper.tex#L9790) | [`GMP.Execution.Code.buildRows_exact`](../GMP/Execution/Initialize.lean#L73) | Library |
| 121 | [9792](../paper/paper.tex#L9792) | [`GMP.Execution.Code.explicit_spec`](../GMP/Execution/Append.lean#L51) | Library |
| 121 | [9794](../paper/paper.tex#L9794) | [`GMP.Execution.Code.noFill`](../GMP/Execution/Append.lean#L18) | Library |
| 121 | [9795](../paper/paper.tex#L9795) | [`GMP.guarded`](../GMP.lean#L88) | Library |
| 121 | [9800](../paper/paper.tex#L9800) | [`GMP.Execution.Table.implement_protected`](../GMP/Execution/GuardedTable.lean#L70) | Library |
| 121 | [9808](../paper/paper.tex#L9808) | [`GMP.Execution.Direct`](../GMP/Execution/Direct.lean) | Module |
| 121 | [9820](../paper/paper.tex#L9820) | [`GMP.unit_literals`](../GMP.lean#L102) | Library |
| 122 | [9845](../paper/paper.tex#L9845) | [`GMP.Execution.Constants.runs`](../GMP/Constants/Rewrite.lean#L38) | Library |
| 122 | [9874](../paper/paper.tex#L9874) | [`GMP.safe_access`](../GMP.lean#L106) | Library |
| 122 | [9916](../paper/paper.tex#L9916) | [`GMP.Execution.Code.Defined`](../GMP/Execution/Domains.lean#L58) | Library |
| 122 | [9918](../paper/paper.tex#L9918) | [`GMP.Execution.Code.Safe`](../GMP/Bounded/Program.lean#L49) | Library |

## Endpoint reads and the cost of a run

| Page | TeX line | Lean source | Kind |
| ---: | ---: | --- | --- |
| 123 | [9972](../paper/paper.tex#L9972) | [`GMP.Locality.Program`](../GMP/Locality/Program.lean) | Module |
| 123 | [9973](../paper/paper.tex#L9973) | [`GMP.Locality.Guarded`](../GMP/Locality/Guarded.lean) | Module |
| 124 | [10009](../paper/paper.tex#L10009) | [`GMP.Locality.Inputs`](../GMP/Locality/Inputs.lean) | Module |
| 124 | [10010](../paper/paper.tex#L10010) | [`GMP.Locality.AttainArray`](../GMP/Locality/AttainArray.lean) | Module |
| 124 | [10037](../paper/paper.tex#L10037) | [`GMP.sensitive`](../GMP.lean#L129) | Library |
| 124 | [10044](../paper/paper.tex#L10044) | [`GMP.safeguarded`](../GMP.lean#L134) | Library |
| 124 | [10063](../paper/paper.tex#L10063) | [`GMP.Strict.Traversal`](../GMP/Strict/Traversal.lean) | Module |
| 125 | [10091](../paper/paper.tex#L10091) | [`GMP.Execution.Floor.stable`](../Tests/GuardCosts.lean#L184) | Test |
| 125 | [10093](../paper/paper.tex#L10093) | [`GMP.Sharp.tight`](../Tests/Sharp.lean#L70) | Test |
| 125 | [10098](../paper/paper.tex#L10098) | [`GMP.Near.Owners.Window.work`](../GMP/Near/Owners/Generate.lean#L40) | Library |
| 125 | [10149](../paper/paper.tex#L10149) | [`GMP.Crossed.one_crossing`](../Tests/Crossed.lean#L320) | Test |
| 126 | [10151](../paper/paper.tex#L10151) | [`GMP.Crossed.projection_matters`](../Tests/Crossed.lean#L357) | Test |
| 126 | [10214](../paper/paper.tex#L10214) | [`GMP.Compact.exact`](../GMP/Stable/Price.lean#L19) | Library |
| 126 | [10214](../paper/paper.tex#L10214) | [`GMP.Compact.exact_outer`](../GMP/Stable/Price.lean#L49) | Library |

## How the solver is assembled

| Page | TeX line | Lean source | Kind |
| ---: | ---: | --- | --- |
| 126 | [10222](../paper/paper.tex#L10222) | [`GMP.Search.freeze`](../GMP/Search.lean#L50) | Library |
| 126 | [10224](../paper/paper.tex#L10224) | [`GMP.Search.Schedule.Correct.freeze`](../GMP/Time/Search/Methods.lean#L30) | Field |
| 126 | [10224](../paper/paper.tex#L10224) | [`GMP.Search.Schedule.Correct`](../GMP/Time/Search/Methods.lean#L21) | Library |
| 126 | [10229](../paper/paper.tex#L10229) | [`GMP.Search.Roots.chart_active`](../GMP/Time/Search/Roots.lean#L100) | Library |
| 126 | [10230](../paper/paper.tex#L10230) | [`GMP.Tree.setup_spec`](../GMP/Tree.lean#L67) | Library |
| 127 | [10233](../paper/paper.tex#L10233) | [`GMP.Search.Change.RootIds.build_spec`](../GMP/Time/Search/RootIds.lean#L92) | Library |
| 127 | [10236](../paper/paper.tex#L10236) | [`GMP.Panels.Short.Vital`](../GMP/Panels/Short.lean#L37) | Library |
| 127 | [10238](../paper/paper.tex#L10238) | [`GMP.Panels.Board.Possible`](../GMP/Panels/Board.lean#L63) | Library |
| 127 | [10240](../paper/paper.tex#L10240) | [`GMP.Panels.Direction.possible_iff`](../GMP/Panels/Direction/Palette.lean#L247) | Library |
| 127 | [10245](../paper/paper.tex#L10245) | [`GMP.Queries.Digit.System`](../GMP/Queries/Digit/System.lean) | Module |
| 127 | [10248](../paper/paper.tex#L10248) | [`GMP.Queries.Net.Search`](../GMP/Queries/Net/Search.lean) | Module |
| 127 | [10260](../paper/paper.tex#L10260) | [`GMP.Refresh.Frame.swaps`](../GMP/Refresh/Route.lean#L67) | Library |
| 127 | [10261](../paper/paper.tex#L10261) | [`GMP.Panels.FrozenChart.Bag`](../GMP/Panels/Bag.lean#L34) | Library |
| 127 | [10262](../paper/paper.tex#L10262) | [`GMP.Panels.FrozenChart.Bag.regular_K`](../GMP/Refresh/Board.lean#L44) | Library |
| 127 | [10262](../paper/paper.tex#L10262) | [`GMP.Panels.FrozenChart.Bag.lookup_entry`](../GMP/Refresh/Board.lean#L51) | Library |
| 127 | [10264](../paper/paper.tex#L10264) | [`GMP.Panels.FrozenChart.Bag.tree_residual`](../GMP/Refresh/Bridge.lean#L52) | Library |
| 127 | [10266](../paper/paper.tex#L10266) | [`GMP.Four.Scene.Sound.resolve`](../GMP/Four/Resolved.lean#L73) | Library |
| 127 | [10268](../paper/paper.tex#L10268) | [`GMP.Four.Scene.Seal.move`](../GMP/Four/Motion.lean#L79) | Library |
| 127 | [10270](../paper/paper.tex#L10270) | [`GMP.Four.Scene.once`](../GMP/Four/Once.lean#L42) | Library |
| 127 | [10272](../paper/paper.tex#L10272) | [`GMP.Records.directions`](../GMP/Panels/Direction/Geometry.lean#L12) | Library |
| 127 | [10274](../paper/paper.tex#L10274) | [`GMP.Records.short_program`](../GMP/Panels/Direction/Geometry.lean#L16) | Library |
| 127 | [10279](../paper/paper.tex#L10279) | [`GMP.Correction.History`](../GMP/Correction/History.lean) | Module |
| 127 | [10284](../paper/paper.tex#L10284) | [`GMP.Press.two_name_program`](../GMP/Mid/Finish.lean#L55) | Library |
| 127 | [10288](../paper/paper.tex#L10288) | [`GMP.Third.three_name_program`](../GMP.lean#L55) | Library |
| 127 | [10290](../paper/paper.tex#L10290) | [`GMP.Panels.Thick.device`](../GMP/Panels/Thick/Device.lean#L335) | Library |
| 127 | [10294](../paper/paper.tex#L10294) | [`GMP.Capped.table_spec`](../GMP/Capped/Adapter.lean#L54) | Library |
| 127 | [10297](../paper/paper.tex#L10297) | [`GMP.Time.jUnit`](../GMP/Time/Units.lean#L23) | Library |
| 127 | [10298](../paper/paper.tex#L10298) | [`GMP.Time.cap_budget`](../GMP/Time/Caps.lean#L49) | Library |
| 127 | [10301](../paper/paper.tex#L10301) | [`GMP.Capped.count_j3`](../GMP/Capped/Count.lean#L55) | Library |
| 127 | [10302](../paper/paper.tex#L10302) | [`GMP.Capped.split_sum`](../GMP/Capped/Split.lean#L35) | Library |
| 127 | [10303](../paper/paper.tex#L10303) | [`GMP.Capped.away`](../GMP/Capped/Split.lean#L19) | Library |
| 127 | [10309](../paper/paper.tex#L10309) | [`GMP.Sunrise.packed_program`](../GMP/Sunrise/Programs.lean#L21) | Library |
| 128 | [10310](../paper/paper.tex#L10310) | [`GMP.Sunrise.plain_program`](../GMP/Sunrise/Programs.lean#L19) | Library |
| 128 | [10315](../paper/paper.tex#L10315) | [`GMP.Search.U1.correct`](../GMP/Time/Search.lean#L29) | Library |
| 128 | [10318](../paper/paper.tex#L10318) | [`GMP.Search.Ordered.Input.measured`](../GMP/Time/Search/HI.lean#L72) | Library |
| 128 | [10320](../paper/paper.tex#L10320) | [`GMP.Search.Ordered.Input.measured_span`](../GMP/Time/Search/Stop.lean#L76) | Library |
| 128 | [10325](../paper/paper.tex#L10325) | [`GMP.Search.Audit`](../GMP/Audit/Search.lean#L17) | Namespace |
| 128 | [10325](../paper/paper.tex#L10325) | [`GMP.Search.Audit.relations`](../GMP/Audit/Search.lean#L94) | Library |
| 128 | [10326](../paper/paper.tex#L10326) | [`GMP.Search.Audit.relay`](../GMP/Audit/Search.lean#L258) | Library |
| 128 | [10328](../paper/paper.tex#L10328) | [`GMP.Search.Audit.daily`](../GMP/Audit/Search.lean#L217) | Library |
| 128 | [10329](../paper/paper.tex#L10329) | [`GMP.Panels.Shelf.solver_of_clients`](../GMP/Panels/Schedule/Bridge.lean#L70) | Library |
| 128 | [10331](../paper/paper.tex#L10331) | [`GMP.Capped.Laws.tally`](../GMP/Capped.lean#L27) | Library |
| 128 | [10334](../paper/paper.tex#L10334) | [`GMP.Time.Contracts.finalCheck`](../GMP/Time/Contracts.lean#L25) | Field |
| 128 | [10335](../paper/paper.tex#L10335) | [`GMP.Panels.Shelf.assemble`](../GMP/Panels/Schedule/Shelf.lean#L499) | Library |
| 128 | [10338](../paper/paper.tex#L10338) | [`GMP.uniform_solver`](../GMP.lean#L59) | Library |
| 128 | [10341](../paper/paper.tex#L10341) | [`GMP.screened`](../GMP.lean#L64) | Library |
| 128 | [10342](../paper/paper.tex#L10342) | [`GMP.Screen.solve`](../GMP/Screen/Verify.lean#L65) | Library |
| 128 | [10361](../paper/paper.tex#L10361) | [`GMP.Search.City.Sequence`](../Tests/CityProof.lean#L25) | Namespace |
| 128 | [10361](../paper/paper.tex#L10361) | [`GMP.Search.City.Sequence.measured`](../Tests/CityProof.lean#L71) | Test |
| 128 | [10367](../paper/paper.tex#L10367) | [`GMP.Search.Coffer.push`](../GMP/Time/Search/CofferPush.lean#L31) | Library |
| 128 | [10371](../paper/paper.tex#L10371) | [`GMP.Search.City.Sequence.stable`](../Tests/CityPrefix.lean#L73) | Test |

## Executions and stopping tests

| Page | TeX line | Lean source | Kind |
| ---: | ---: | --- | --- |
| 128 | [10378](../paper/paper.tex#L10378) | [`GMP.Screen.compile`](../GMP/Screen/Dispatch.lean#L25) | Library |
| 128 | [10380](../paper/paper.tex#L10380) | [`GMP.Screen.probe`](../GMP/Screen/Dispatch.lean#L32) | Library |
| 128 | [10381](../paper/paper.tex#L10381) | [`GMP.Screen.exact_run`](../GMP/Screen/Dispatch.lean#L58) | Library |
| 129 | [10409](../paper/paper.tex#L10409) | [`GMP.Screen.exact_price`](../GMP/Screen/Exact.lean#L224) | Library |
| 129 | [10410](../paper/paper.tex#L10410) | [`GMP.Screen.observed_price`](../GMP/Screen/Exact.lean#L239) | Library |
| 130 | [10543](../paper/paper.tex#L10543) | [`GMP.observable`](../GMP.lean#L96) | Library |
| 130 | [10545](../paper/paper.tex#L10545) | [`GMP.Shortcut.inspect`](../GMP/Shortcut/Readout.lean#L21) | Library |
| 131 | [10556](../paper/paper.tex#L10556) | [`GMP.Shortcut.complete`](../GMP/Shortcut/Prices.lean#L53) | Library |
| 131 | [10606](../paper/paper.tex#L10606) | [`GMP.Shortcut.exact_price`](../GMP/Shortcut/Formula.lean#L67) | Library |
| 132 | [10639](../paper/paper.tex#L10639) | [`GMP.Compact.wrapper_spec`](../GMP/Compact/Program.lean#L31) | Library |
| 132 | [10657](../paper/paper.tex#L10657) | [`GMP.Compact.probe`](../GMP/Compact/Program.lean#L53) | Library |
| 132 | [10660](../paper/paper.tex#L10660) | [`GMP.Compact.execution`](../GMP/Compact/Program.lean#L58) | Library |
| 132 | [10662](../paper/paper.tex#L10662) | [`GMP.compact`](../GMP.lean#L119) | Library |
| 132 | [10664](../paper/paper.tex#L10664) | [`GMP.Compact.complete`](../GMP/Compact/Certificate.lean#L51) | Library |
| 132 | [10687](../paper/paper.tex#L10687) | [`GMP.Compact.miss_trace`](../GMP/Stable/Miss.lean#L58) | Library |
| 132 | [10688](../paper/paper.tex#L10688) | [`GMP.Compact.resume_trace`](../GMP/Stable/Miss.lean#L96) | Library |
| 132 | [10713](../paper/paper.tex#L10713) | [`GMP.Adaptive.compare_run`](../GMP/Adaptive/Compare.lean#L82) | Library |
| 133 | [10733](../paper/paper.tex#L10733) | [`GMP.adaptive`](../GMP.lean#L124) | Library |
| 133 | [10734](../paper/paper.tex#L10734) | [`GMP.Adaptive.complete`](../GMP/Adaptive/Success.lean#L55) | Library |
| 133 | [10804](../paper/paper.tex#L10804) | [`GMP.Locality.Bounds`](../GMP/Locality/Bounds.lean) | Module |
| 134 | [10819](../paper/paper.tex#L10819) | [`GMP.Batch.maximum`](../GMP/Batch.lean#L66) | Library |

## Files cited by path

These entries retain the file names in the paper. A citation to a test or example file need not name an individual theorem.

| Section | Page | TeX line | Source file |
| ---: | ---: | ---: | --- |
| 1 | 2 | [228](../paper/paper.tex#L228) | [`Tests/RawMatching.lean`](../Tests/RawMatching.lean) |
| 2 | 16 | [1387](../paper/paper.tex#L1387) | [`Tests/Simultaneous.lean`](../Tests/Simultaneous.lean) |
| 9 | 40 | [3330](../paper/paper.tex#L3330) | [`examples/restart.py`](../examples/restart.py) |
| 10 | 49 | [4070](../paper/paper.tex#L4070) | [`Tests/Correction.lean`](../Tests/Correction.lean) |
| 13 | 84 | [6845](../paper/paper.tex#L6845) | [`Tests/RelationWidth.lean`](../Tests/RelationWidth.lean) |
| 14 | 96 | [7795](../paper/paper.tex#L7795) | [`Tests/Address13.lean`](../Tests/Address13.lean) |
| 14 | 108 | [8698](../paper/paper.tex#L8698) | [`Tests/NearSwitch.lean`](../Tests/NearSwitch.lean) |
| 14 | 108 | [8737](../paper/paper.tex#L8737) | [`Tests/NearCapacity.lean`](../Tests/NearCapacity.lean) |
| 14 | 108 | [8740](../paper/paper.tex#L8740) | [`Tests/NearPath.lean`](../Tests/NearPath.lean) |
| 14 | 108 | [8741](../paper/paper.tex#L8741) | [`Tests/NearGrouped.lean`](../Tests/NearGrouped.lean) |
| 14 | 108 | [8748](../paper/paper.tex#L8748) | [`Tests/NearRun.lean`](../Tests/NearRun.lean) |
| 14 | 111 | [8936](../paper/paper.tex#L8936) | [`Tests/LocalWidth.lean`](../Tests/LocalWidth.lean) |
| 15 | 112 | [9084](../paper/paper.tex#L9084) | [`Tests/QuotaPowers.lean`](../Tests/QuotaPowers.lean) |
| 15 | 113 | [9105](../paper/paper.tex#L9105) | [`Tests/ContactSum.lean`](../Tests/ContactSum.lean) |
| 15 | 113 | [9108](../paper/paper.tex#L9108) | [`Tests/SquaredLengths.lean`](../Tests/SquaredLengths.lean) |
| 15 | 114 | [9247](../paper/paper.tex#L9247) | [`Tests/Days.lean`](../Tests/Days.lean) |
| 15 | 115 | [9349](../paper/paper.tex#L9349) | [`Tests/LongRun.lean`](../Tests/LongRun.lean) |
| 15 | 116 | [9420](../paper/paper.tex#L9420) | [`Tests/FourStars.lean`](../Tests/FourStars.lean) |
| 15 | 116 | [9431](../paper/paper.tex#L9431) | [`Tests/Quota.lean`](../Tests/Quota.lean) |
| 15 | 117 | [9467](../paper/paper.tex#L9467) | [`Tests/QuotaRun.lean`](../Tests/QuotaRun.lean) |
| 15 | 117 | [9469](../paper/paper.tex#L9469) | [`Tests/QuotaTally.lean`](../Tests/QuotaTally.lean) |
| 15 | 117 | [9482](../paper/paper.tex#L9482) | [`Tests/QuotaLedger.lean`](../Tests/QuotaLedger.lean) |
| 16 | 117 | [9492](../paper/paper.tex#L9492) | [`GMP.lean`](../GMP.lean) |
| 16 | 119 | [9648](../paper/paper.tex#L9648) | [`Tests/Addresses.lean`](../Tests/Addresses.lean) |
| 16 | 120 | [9714](../paper/paper.tex#L9714) | [`Tests/Rack.lean`](../Tests/Rack.lean) |
| 16 | 120 | [9751](../paper/paper.tex#L9751) | [`Tests/RunTable.lean`](../Tests/RunTable.lean) |
| 16 | 120 | [9756](../paper/paper.tex#L9756) | [`Tests/Span.lean`](../Tests/Span.lean) |
| 16 | 121 | [9809](../paper/paper.tex#L9809) | [`Tests/Direct.lean`](../Tests/Direct.lean) |
| 16 | 121 | [9815](../paper/paper.tex#L9815) | [`Tests/TableCost.lean`](../Tests/TableCost.lean) |
| 16 | 122 | [9853](../paper/paper.tex#L9853) | [`Tests/Constants.lean`](../Tests/Constants.lean) |
| 16 | 123 | [9926](../paper/paper.tex#L9926) | [`Tests/Bounded.lean`](../Tests/Bounded.lean) |
| 16 | 124 | [10031](../paper/paper.tex#L10031) | [`Tests/Nine.lean`](../Tests/Nine.lean) |
| 16 | 124 | [10031](../paper/paper.tex#L10031) | [`Tests/NineSchedule.lean`](../Tests/NineSchedule.lean) |
| 16 | 125 | [10066](../paper/paper.tex#L10066) | [`Tests/GuardedReads.lean`](../Tests/GuardedReads.lean) |
| 16 | 125 | [10090](../paper/paper.tex#L10090) | [`Tests/GuardCosts.lean`](../Tests/GuardCosts.lean) |
| 16 | 125 | [10092](../paper/paper.tex#L10092) | [`Tests/Sharp.lean`](../Tests/Sharp.lean) |
| 16 | 125 | [10104](../paper/paper.tex#L10104) | [`Tests/Owner.lean`](../Tests/Owner.lean) |
| 16 | 125 | [10123](../paper/paper.tex#L10123) | [`Tests/Lookup.lean`](../Tests/Lookup.lean) |
| 16 | 125 | [10125](../paper/paper.tex#L10125) | [`Tests/LookupSetup.lean`](../Tests/LookupSetup.lean) |
| 16 | 125 | [10144](../paper/paper.tex#L10144) | [`examples/crossed.py`](../examples/crossed.py) |
| 16 | 125 | [10147](../paper/paper.tex#L10147) | [`Tests/Crossed.lean`](../Tests/Crossed.lean) |
| 16 | 126 | [10216](../paper/paper.tex#L10216) | [`Tests/Stable.lean`](../Tests/Stable.lean) |
| 16 | 128 | [10362](../paper/paper.tex#L10362) | [`Tests/CityProof.lean`](../Tests/CityProof.lean) |
| 16 | 128 | [10369](../paper/paper.tex#L10369) | [`Tests/CityUpload.lean`](../Tests/CityUpload.lean) |
| 16 | 128 | [10371](../paper/paper.tex#L10371) | [`Tests/CityPrefix.lean`](../Tests/CityPrefix.lean) |
| 16 | 129 | [10429](../paper/paper.tex#L10429) | [`Tests/Profile.lean`](../Tests/Profile.lean) |
| 16 | 129 | [10449](../paper/paper.tex#L10449) | [`examples/two_updates.py`](../examples/two_updates.py) |
| 16 | 129 | [10451](../paper/paper.tex#L10451) | [`Tests/Nineteen.lean`](../Tests/Nineteen.lean) |
| 16 | 130 | [10491](../paper/paper.tex#L10491) | [`Tests/RawUpper.lean`](../Tests/RawUpper.lean) |
| 16 | 130 | [10492](../paper/paper.tex#L10492) | [`Tests/RawScan.lean`](../Tests/RawScan.lean) |
| 16 | 131 | [10566](../paper/paper.tex#L10566) | [`Tests/Stopping.lean`](../Tests/Stopping.lean) |
| 16 | 131 | [10622](../paper/paper.tex#L10622) | [`Tests/VertexNames.lean`](../Tests/VertexNames.lean) |
| 16 | 132 | [10678](../paper/paper.tex#L10678) | [`examples/Simplified.lean`](../examples/Simplified.lean) |
| 16 | 132 | [10680](../paper/paper.tex#L10680) | [`Tests/Cutover.lean`](../Tests/Cutover.lean) |
| 16 | 133 | [10780](../paper/paper.tex#L10780) | [`Tests/Connected.lean`](../Tests/Connected.lean) |
| 16 | 133 | [10789](../paper/paper.tex#L10789) | [`Tests/Adaptive.lean`](../Tests/Adaptive.lean) |
| 16 | 134 | [10812](../paper/paper.tex#L10812) | [`examples/Screen.lean`](../examples/Screen.lean) |
| 16 | 134 | [10813](../paper/paper.tex#L10813) | [`examples/Certified.lean`](../examples/Certified.lean) |
| 16 | 134 | [10847](../paper/paper.tex#L10847) | [`scripts/Exclusions.lean`](../scripts/Exclusions.lean) |
