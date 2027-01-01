# 探索要求の準備と圧縮された根の探索

[DemandAudit](../FastLDMI/DemandAudit.lean) は `FastLDMI.Audit.DemandTrace` にあります。
対象は [上位の探索セッション](../FastLDMI/Execution/Subcall/Upper.lean) で `ask` と `respond` の間に置かれた二つの操作です。
ここでの `prepare` は検索用キャッシュからのデータ取得です。別の命令である、下位の区間処理を準備する `Listing.Page` とは区別してください。
前後の要求作成と返答処理は [Marked.md](Marked.md) で説明しています。

[Model](../FastLDMI/Audit/DemandTrace/Model.lean) の `make` が、キャッシュ、探索用の設定と軸、手続きと幅をまとめます。
[Bind](../FastLDMI/Audit/DemandTrace/Bind.lean) の `chain` は、直前の処理が返した値を格納し、続きに渡します。
[Ledger](../FastLDMI/Audit/DemandTrace/Ledger.lean) の `bill` は、この操作列の総費用を基本操作数と呼出し先の費用の和に分解します。
呼出しには、事前に与えた費用や任意の解答を収める欄がありません。
列は証明用の観測量です。

## キャッシュの取出し

[prepare_exact](../FastLDMI/Audit/DemandTrace/Prepare.lean) は任意のキャッシュ要求について、返り値と費用が [Cache.Rig.prepare](../FastLDMI/Global/Cache/Report.lean) に一致することを示します。
[take](../FastLDMI/Audit/DemandTrace/Take.lean) では有無を調べ、存在するときに限り、保存時と要求時の二つの幅を両方向に比較します。
幅が一致したときの型の移送は、すでに格納された配列の参照を同じ位置で読み出すためのものです。

| 状態 | 総費用 | 補題 |
| --- | --- | --- |
| キャッシュなし | 21 | `absent` |
| 幅の不一致 | 35 | `mismatch` |
| 幅の一致 | \(127 + 65v + 19v^2 + \mathrm{plan.time}\) | `ready` |

[Branches](../FastLDMI/Audit/DemandTrace/Branches.lean) と [Observe](../FastLDMI/Audit/DemandTrace/Observe.lean) がこの内訳を証明します。
\(v\) は元の軸の長さ `rig.axes.len` です。成功時の基本操作数は \(66 + \mathrm{readTime}\) です。
外側の手続きは [Hardware.raw](../FastLDMI/Global/Concrete/Root.lean) が設定する計画 `rig.plan` をちょうど一度呼び出します。
計画は [Depot.make](../FastLDMI/Global/Depot/Build.lean) で補助位置の割当表を作り、[SizePlan.tags](../FastLDMI/Global/Cache/Menu.lean) で処理する寸法ごとのタグを作ります。
失敗時はどちらも呼び出しません。

[readout](../FastLDMI/Audit/DemandTrace/Read.lean) は、対応する物理座標を二つ読んでから行と成分を読む動作を各成分で繰り返します。
子の大きさを求める [number](../FastLDMI/Audit/DemandTrace/Number.lean) は、配列の全要素を 0 にした後、
親を一つずつ参照して対応する欄を増やします。`addressable` が親配列によらず各件数を \(v\) 以下に抑えます。
[Cells](../FastLDMI/Audit/DemandTrace/Cells.lean) ではその件数で記録を引き、該当なしで使う既定のセルも明示的に作ります。
[CellCost](../FastLDMI/Audit/DemandTrace/CellCost.lean) を合わせると、読出し部の単位操作数は次の和になります。

\[
  28 + (6 + v(8 + 19v)) + (8 + 26v) + (19 + 31v)
  = 61 + 65v + 19v^2 .
\]

## 探索とその実行可能性

[solve_exact](../FastLDMI/Audit/DemandTrace/Solve.lean) は [Platter.Concrete.search](../FastLDMI/Global/Concrete/Search.lean) の記述と、入口から返答までの操作列とを任意の引数で照合します。
[solve_calls と solve_count](../FastLDMI/Audit/DemandTrace/LedgerSolve.lean) は、
基本操作が 81 単位と相手軸表 `tab axis opposite` の作成費であり、
別途 `form` と `routine` をこの順に各一回実行することを示します。
`routine` の呼出し費用は入口の 1 単位と本体の実行時間の和です。
[query](../FastLDMI/Audit/DemandTrace/Inquiry.lean) は、`form` で作った同一の表の参照と現在の要求から、最後の呼出しの引数を作ります。

[Pulse.call](../FastLDMI/Pulse/Task.lean) は、実行が存在しない引数も含めて記述を全域関数として扱うために既定値を持ちます。
実際に正しい要求で既定値の分岐に頼らないことが、任意の引数に対する照合とは別に必要です。
[solve_domain](../FastLDMI/Audit/DemandTrace/Domain.lean) は、元の [探索の正当性定理](../FastLDMI/Platter/Search.lean) と同じ
`Platter.Scene`、行列と対応の条件、幅、探索範囲などの仮定の下でこれを証明します。

* [covered](../FastLDMI/Audit/DemandTrace/Loop.lean) は、`form` 内で構築した子リストとマスクに従い、処理対象となったすべての子について、
  空でない頂点列を得ることを示します。[issue_paid](../FastLDMI/Audit/DemandTrace/Local.lean) は、その列と計算済みの逆引き表を使った手続きの実行を保証します。
* [search_paid](../FastLDMI/Audit/DemandTrace/Reach.lean) は、構築済みの表から受け渡した引数に対し、最後の手続きが有限時間で実行されることを示します。
  [solve_iff](../FastLDMI/Audit/DemandTrace/Entry.lean) は、その実行で得た解に返答処理を施し、その実行時間に前後の時間を加えたものが観測結果と一致することを示します。

この照合で使う `Platter.Scene` などの証明は、基本操作の列や分岐先を決めるデータとして実行時に渡されません。
