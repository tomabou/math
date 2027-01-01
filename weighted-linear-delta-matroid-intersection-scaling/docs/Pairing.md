# 計算の値と費用をどこで使うか

[手続き間の対応](Listing.md) に加え、時間モナド内部で、計算の値を取り出して使うとき費用がどこに現れるかを検査しています。個別の Lean 証明は [FastLDMI.ProjectionCosts](../FastLDMI/ProjectionCosts.lean) から読み込めます。

## 局所的に加算されない場合

例えば表作成で `f i` が値と費用を返すとき、各位置 $i$ の値の表を作り、費用は同じ位置を巡回するループで足します。位置によって費用が変わります。下表の前半はこうしたループに、後半は呼び出し元での計上や償却解析に対応します。件数は下記の補助検査が個別に照合する箇所の数です。

| 対象 | 件数 | 計上場所と Lean の定理 |
| --- | ---: | --- |
| `Pulse.tab`, `Pulse.mask` | 2 | [Cells.tab_exact, mask_exact](../FastLDMI/Audit/Cells.lean) が添字列に沿って計算し、結果と費用を復元 |
| `MM.tabulate` | 1 | [Tabulate.exact](../FastLDMI/Audit/Tabulate.lean) が各位置の表への書き込みを展開 |
| `DTree.Registry.build` | 1 | [Registry.fresh_build](../FastLDMI/Execution/Typed.lean) がラベル表の作成、各欄への書き込み、固定費に分解 |
| `Seed.check` | 1 | [Scan.check_exact](../FastLDMI/Audit/Scan.lean) が二重走査での計算を照合 |
| `TF.setup`, `BuildMany.panel`, `Loom.openSet` | 3 | [setup_exact](../FastLDMI/Audit/Sites/Setup.lean)、[panel_exact](../FastLDMI/Audit/Sites/Panel.lean)、[open_exact](../FastLDMI/Audit/Sites/Allow.lean) が走査および各位置で行う処理を照合 |
| `Hardware.wake` | 2 | [open_eq](../FastLDMI/Audit/Pair/Startup.lean) が各層で `Sensor.start` と `Station.start` の結果と両費用を加えた再帰に一致 |
| `Hardware.probe` | 1 | [trial_eq, seed_in_table](../FastLDMI/Audit/Pair/Probe.lean) が初期化 `seed` の費用を返す表の側の費用に含めることを確認 |
| `Row.loadPages` | 1 | [load_actual](../FastLDMI/Audit/Pair/PageLoad.lean) が各 `Page.load` の費用を足す実装で同じ表を得て、幅ごとに確保した費用以下となることを証明。[ページ表](PageAudit.md) も参照 |
| `Wire.descend`, `Wire.conclude` | 3 | [pull_eq](../FastLDMI/Audit/Pair/Descent.lean) が縮小、再帰呼び出し、復号、層の処理を順に加算。[consume_eq, finish_eq](../FastLDMI/Audit/Pair/Conclusion.lean) が、受け取った計算の費用を呼び出し元の `Wire.direct` で加えることを示す |
| `BandInput.extract` | 1 | [read_eq, period_eq](../FastLDMI/Audit/Pair/Restore.lean) が復元に必要なデータだけを取り出し、探索の費用を `issue` で加えることを示す |
| `Swift.physicalValue` | 1 | [publish_eq, includes_answer](../FastLDMI/Audit/Pair/Physical.lean) が入力となる解、図表、表示の費用を含むことを示す。[読出し処理](../FastLDMI/Audit/Reader/Run.lean) も参照 |
| `Registry.budget`, `Hardware.runBurst` | 2 | 以下の残高の補題 |

## 残高が増減する箇所

辞書更新の償却費用 $n$ と、その前後の残高 $x,y$ を使い、[Credit.settled](../FastLDMI/Blocking/Pipe/Tier/LiteCredit.lean) は $n+x-y$ を自然数で計算します。[directory_paid](../FastLDMI/Audit/Pair/Direct.lean) は、表への更新そのものの費用がこの式以下であることを示します。

[rawBurst](../FastLDMI/Audit/Pair/Burst.lean) は、残高を参照せず、分岐に応じて要求・受信などの費用を直接足す実装です。これを $R$、元の `runBurst` を $U$、開始・終了時の残高を $b_0,b_1$ とします。

* [raw_burst_paid](../FastLDMI/Audit/Pair/Balance.lean) は、任意の反復上限、受信列、初期状態で返り値が一致し、$R.\mathrm{cost}+b_0\le U.\mathrm{cost}+b_1$ となることを示します。
* [raw_balance](../FastLDMI/Audit/Pair/Exact.lean) は、処理系と入力列が対応するという実行時の条件の下で、上式が等号になることを帰納法で証明します。各段で $y\le n+x$ が成り立ち、中間の残高は消えます。
* [raw_valid](../FastLDMI/Audit/Pair/Direct.lean) は、直接足した費用自体が、比較対象の `Flow.pump` の費用の128倍以下であることを証明します。

## 検査の範囲

[PairAudit.lean](../PairAudit.lean) は [CostAudit.lean](../CostAudit.lean) と同じ六つの定義から宣言をたどります。五種類の計時構造体の構築で、値の式中に現れる計時結果の射影を調べます。変数名が同じでも束縛位置で区別し、局所的な別名をたどります。同じ構築の中で同じ計算の値を複数回使う場合は一つにまとめます。

費用側は加算をたどります。乗算や減算の中に式が現れるだけでは直接の加算とは数えません。局所的に一致しないものは外側の構築にも照合します。残りは上の表に対応する宣言、束縛の種類、由来、定理の存在と定理文の参照先を確認します。費用が別の変数のものになった場合、零を掛けた場合、同名の別変数の場合などのテストも含みます。

この検査は実装変更時の見落としを探す補助手段です。任意の Lean 項の意味や、関数引数の評価回数、すべての分岐の対応を判定するものではありません。値と費用を対のまま渡す場合や費用式だけに現れる処理には、[反復回数](Products.md)、[集計と分岐](BranchCosts.md)、[実引数](Operands.md) などの個別の証明があります。主定理の証明は検査結果を仮定していません。
