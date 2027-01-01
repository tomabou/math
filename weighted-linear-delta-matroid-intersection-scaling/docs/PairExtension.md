# 値と費用の照合を18個の定義に拡張

追加の Lean 証明は [FastLDMI.Pair24](../FastLDMI/Pair24.lean)、名前空間は `FastLDMI.ChargePairs` です。検査用の [PairAudit.lean](../PairAudit.lean) はこの証明に依存します。証明側は検査の成否を仮定しません。

## 命令の位置ごとに成立する等式

* `ChargePairs.replay_exact` は、展開後の任意の命令列に対して成立します。基本命令にはその種類を、呼出しには実引数を含む名前 `k` と `method a test n x y k` が返す型付きの計時結果を、元の順序を保って記録します。各位置の請求は基本命令なら1、呼出しならその計時結果の `.cost` です。記録から元の命令列、`primitives`、`invocations`、位置ごとの `fee` を復元し、呼出し分の和が `namedBill`、総和が `bill` と一致します。記録は実行の観測用です。実行に答えや時間を渡す入力には使いません。
* `ChargePairs.align` は `Evaluates` の実行と、同じ出力候補に対する `Recording.Records`、`Recording.Bill`、`Movement.Runs`、`ServiceSteps.Emits` を照合します。候補の答えは元の実行の答えと一致します。与えたスカラー記録を作る `Saved.Runs` の有限記述が一意に定まり、すべての位置の対応 `Positions` を満たします。記録を指定しない場合には保存セルの有限記述に複数の表し方があり得ます。歪対称入力でこれらの観測が存在することは `ChargePairs.supplied` が保証します。
* `Positions` の各行 `At` は記録、元のトークン、移動計算を置き換えたトークン、展開後の命令ブロックを同じ位置に置きます。ブロックの答えが前後双方の観測値と一致し、記録に対する請求額を $u$、置換後の費用を $v$ とすると $0<v\le u$ です。ブロックの記録中の費用の和は $v$ です。このため差額 $u-v$ は自然数の切捨ての影響を受けません。
* `Positions.cut` と `partial_bill` は、元のトークンの任意の先頭 $m$ 個に対応する展開列 $L_m$ について、次の等式を証明します。完了したブロックでの等式なので、後続のブロックから費用を充当しません。

$$
|\mathrm{primitives}(L_m)| + \mathrm{namedBill}(L_m)
+ \sum_{i<m}(u_i-v_i) = \sum_{i<m}u_i .
$$

列長を超えて指定した部分は Lean の `List.take` に従い全列を取ります。全列の場合には `Same.overall` が右辺と `ExecutionLog.cost` を結びます。

## 静的検査

最初の6個の定義、校正テスト、五種類の計時構築子の判定法、未一致時の定理照合19件をそのまま実行します。続いて `Saved.Runs, Saved.price, Recording.Records, Recording.Bill, Movement.Runs, Movement.time` と `ServiceSteps` の `Emits, bill, method, namedBill, primitives, invocations` を加えます。新たな12個の定義名が上記の結論と仮定の型（`align`、`Same.mk`、`Exact.mk`）にあることも照合します。

| 追加で値の射影が現れる箇所 | 宣言数 | 射影数 | 照合する定理 |
| --- | ---: | ---: | --- |
| `ClosedActions` | 10 | 22 | 各宣言の `_eq` と `bill_injective` |
| `ClosedPricing` | 4 | 10 | `copy_eq, fused_eq, initial_eq, sweep_eq` |
| `ClosedCapsule` | 32 | 77 | 各宣言の `_eq` と `ChargePairs.base, turn, descent, replay_tape` |
| `Movement` | 2 | 2 | `choose_eq` と `ChargePairs.movement` |
| `WindowSteps.Call.run` | 1 | 2 | `ChargePairs.window` |
| `ServiceSteps.pulseResult` | 1 | 1 | `ChargePairs.kept` |

合計114件はすべて局所的な加算に該当します。個別定理への参照に加え、各宣言で束縛の種類と由来を重複数込みで照合します。例えば `ClosedCapsule.compute` で左右の `passSide` が別々に計上されることは、左右それぞれの束縛位置で照合します。さらに `compute_eq` が同じ結果・費用の対を返すことを示します。

## 診断の範囲

この構文検査は、各式の五種類の計時構築子の値側で明示的に使われる射影から、同じ束縛または項の費用側の加算を探します。定理名の検査はその定理文が対象を直接参照することを確認します。定理の意味を構文だけから推論するものではありません。ここに含まれない観測の根拠は次の通りです。

* `Saved.Recipe.item` は保管中のセルを表す有限記述の意味付けに使います。セル作成の呼出しを読むたびに再実行する想定はありません。`Saved.Recipe.origin`、`Saved.representable_iff`、`Saved.issues` が保管されたオペランドと記述の対応を、`Recording.realize` と `Saved.prices` が同じ位置の費用を保証します。
* `Audit.MarkedTrace.invoke`、`Audit.DemandTrace.plan/form/batch` などは経路と結果を対にし、`Report.ok` に元の結果と経路費用との一致を持ちます。`ServiceSteps.header_paid`、`word_paid`、`prepared`、`searched` が制御値や検索の費用を呼出し元に接続します。
* `Movement.observe`、`Roster.fee` などは結果または費用を観測する定義です。`Roster.price`、`Movement.receipt`、`ServiceSteps.integrated` を使って `ChargePairs.itemize` がこれらを同一の位置で照合します。記録の構成そのものをアルゴリズムの基本操作として課金する主張は含みません。
