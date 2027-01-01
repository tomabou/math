# 選択と実行を分ける箇所

[FastLDMI.ChoiceErase](../FastLDMI/ChoiceErase.lean) の補題の名前空間は `FastLDMI.Audit.ChoiceErase` です。対象は候補の平面、償却解析の情報、疎な表の逆引きです。Lean の証明では古典論理を使います。以下で実行が不要と確認するのは、これらの命題を一手で判定したり、存在証明から無償で解を取り出したりする操作です。

## 重み付き部分問題と費用分析

* [Ray.lean](../FastLDMI/Audit/ChoiceErase/Ray.lean) の `exact_iff` は、`Board.exact` の四つの条件を、返された行ベクトル、台、優先順位を使う `VectorExact` に書き換えます。`rayPoint` が選ぶ平面は、判定 `Point.reads` で参照されません。候補の存在は依然として正当性の条件です。`verified_iff` は同一の `Task.Under` と時間上界のまま、この変更が可能なことを示します。[Program.lean](../FastLDMI/Audit/ChoiceErase/Program.lean) の `desk_task` と `desk_verified` は実際のコンパイラが呼ぶ手続きに適用しています。内積や全候補の検査を単位操作にする主張は含みません。
* [Pressure.record と depth](../FastLDMI/Global/Finder/Peak.lean) は履歴上の重なりを測ります。`Pressure.plan`、`Delivery.stock`、`Strip.arrears`、`Cache.reserve` を経て [Rig.balance](../FastLDMI/Global/Cache/Rig.lean) の解析に使います。[Signal.used](../FastLDMI/Global/Signal/Spent.lean) は `Signal.paid` および不変条件の側で使う個数です。[Reserve.lean](../FastLDMI/Audit/ChoiceErase/Reserve.lean) の `arbitrary_accounts` は、妥当性と残高の両方を任意に取り替えても、解析用の欄を消した後の動作と時計が等しいことを示します。`directDispatch` は実際の四つの操作だけから処理系を組みます。`compiled_direct` は再帰的な組み立ても含めて元のプログラムと定義上等しいことを示します。
* [Unroll.lean](../FastLDMI/Audit/ChoiceErase/Unroll.lean) の `unroll` は一段の再帰方程式です。元の `AtSize` は参照用の解法との等式を証明欄に持ちます。ここでは小さい寸法の手続きだけを受ける `Smaller` を使い、寸法検査と準備の費用も維持します。`Distance.reach`、`Tier.Inventory.size`、`Tier.Guard`、`Meter.rank` は有効性の条件や解析式にも現れます。これらを実行時の検査として呼び出す必要はありません。

## 逆引き表を作る費用と使う費用

[Memo.rowTable](../FastLDMI/Blocking/Pipe/BaseTable.lean) の定義は逆像の存在を調べ、存在すればその一つを選びます。ここは具体的な値に影響します。実装には次の性質を使います。

1. [Scatter.lean](../FastLDMI/Audit/ChoiceErase/Scatter.lean) の `scatter_exact` では、初期内容が任意の配列に順に空セルを書き、各行を `ord i` に書きます。値と時計は `Slot.seed` と一致します。`scatter_inverse` で冷状態の添字欄が正しい逆像になるには `ord` の単射性が必要です。実際の表は `Bank.reverse.injective` を満たします。衝突のある任意のアドレス表は対象外です。
2. [Chain.lean](../FastLDMI/Audit/ChoiceErase/Chain.lean) の `fresh_iff` は、各段の配列の初期内容を独立に変えても、残りの行集合、結果、時計が保存されることを示します。初期内容に関する量化は証明のためのものです。[Wiring.lean](../FastLDMI/Audit/ChoiceErase/Wiring.lean) の `written_iff` では、先に求めた行アドレス表と複製先の表を実際に受け取ります。`installed_tables` は全段について、各スロットの初期化と各行の格納に七項目ずつの書込みが含まれる下界と、同一の設置処理の上界を示します。`installed_handles` は、数値部分が元の行または設置時に一度作った零行への参照であり、保存用の初期マスク欄が設置済みの空集合への参照でよいことを示します。意味上のマスクは別に表現されます。逆像で定まる集合を明示的に展開せずに扱う点は [Boot.mark_ok](../FastLDMI/Blocking/Pipe/Tier/CircuitBootStored.lean) も参照してください。
3. [Read.lean](../FastLDMI/Audit/ChoiceErase/Read.lean) の `ByLookup` と [Use.lean](../FastLDMI/Audit/ChoiceErase/Use.lean) の `paid_lookups` は、設置された各段の四つの照会について、該当する添字欄を読む処理との一致を時計も含めて示します。`pull_eq` は表の値の等式に限ります。任意の関数の計算や、マスク全体の構築を定数時間とみなすものではありません。
4. 物理的な配線の既存の証明には [Installed.attach_eq](../FastLDMI/Blocking/Pipe/Tier/PrimeConnect.lean)、[Face.load_eq](../FastLDMI/Blocking/Pipe/Tier/PrimeSetup.lean)、[seeded_period_iff](../FastLDMI/Blocking/Pipe/Tier/PrimePeriod.lean) があります。いずれも定理で定めた入力条件の下で使います。最終的な読出しと復元は [TIER.md](TIER.md) を参照してください。

## 関連する既存の証明

* [Arbor.Code.many、enter、records](../FastLDMI/Maintain/Code/Merge.lean) と `Arbor.replace` の存在検査では [Micro.Code.existsAt](../FastLDMI/Micro/Forest.lean) が添字を走査します。[Motion.Code.allStarts](../FastLDMI/Motion/Code/Plan.lean) は `starts` を、各添字に `Scan.Machine.Code.check` を適用して計算します。[Sprint.run](../FastLDMI/Global/Sprint/Run.lean) はこれらを含む `runTwo` を `Pulse.eval` で実行します。
* [Scan.State.choose と consider](../FastLDMI/Scan/Select.lean)、`Spoke.waiting`、`Spoke.cycle` は [pulse_exact と tick_exact](../FastLDMI/Execution/Steps/Dispatch.lean)、[search_exact](../FastLDMI/Execution/Steps/Search.lean) の操作列と照合できます。探索全体は [SearchSteps.md](SearchSteps.md) を参照してください。
* `Pulse.result` から実際に費用を払った結果を得る根拠と適用条件は [GuardAudit.md](GuardAudit.md) にあります。

これらは対象ごとの照合です。すべての Lean 定義から古典的選択の名前が消えることを主張するものではありません。
