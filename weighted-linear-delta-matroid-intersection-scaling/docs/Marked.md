# 監視と交換を行う手続きの値・費用の照合

[MarkedAudit](../FastLDMI/MarkedAudit.lean) の補題は `FastLDMI.Audit.MarkedTrace` にあります。
[Controller](../FastLDMI/Global/Marked/Controller.lean) を一つ固定し、初期化、監視、探索要求の作成、探索の返答の処理を対象とします。
証明では入力に対して手続きを実行し、返り値と操作の列を一緒に得ます。
[Service](../FastLDMI/Audit/MarkedTrace/Service.lean) の `boot_exact`、`watch_exact`、`respond_exact` と
[Packet](../FastLDMI/Audit/MarkedTrace/Packet.lean) の `ask_exact` は、これらを元の手続きが返す値と費用に照合します。
列は費用証明で観測する対象です。アルゴリズムによる履歴全体の保存や再走査は必要ありません。

## 手続き間の受け渡し

[Routine](../FastLDMI/Audit/MarkedTrace/Routine.lean) の `Item` には単位費用の基本操作と、型の付いた六種類の呼出しがあります。
`perform` はそれぞれの引数に対し、元の制御器に組み込まれた手続きを選びます。
[Bind](../FastLDMI/Audit/MarkedTrace/Bind.lean) の `invoke` はその実際の返り値を返し、
`chain` は一つの格納を記録してから、その値で続きを実行します。
[Receipts](../FastLDMI/Audit/MarkedTrace/Receipts.lean) の `exact_bill` は同じ列について、総費用が基本操作数と呼出し先の実行費用の和になることを示します。
この分解によって呼出し先が単位時間で使えるようになるわけではありません。例えば `pivot` の費用は
`Forward.pivot c.axes c.kernel X D` の費用そのものです。

| 元の処理 | 呼出し順 | 呼出し先を除く基本操作数 |
| --- | --- | --- |
| `boot` | `basis`。対の数が 0 のときだけ、さらに `install` | 対の数が 0 なら 18、それ以外では 19 |
| `watchProgram` | `watch`、`install` | 44 と `localTime` の和 |
| `ask` | なし | 29 |
| `respond` が `none` を受信 | なし | 7 |
| `respond` が `some (t,d,g)` を受信 | `pivot`、`exchange`、`next` | 78、`selectedAxes` の費用、`localTime` の和 |

順序は [OrderControl](../FastLDMI/Audit/MarkedTrace/OrderControl.lean) と
[OrderReply](../FastLDMI/Audit/MarkedTrace/OrderReply.lean) で、操作数は
[ControlCount](../FastLDMI/Audit/MarkedTrace/ControlCount.lean)、
[RunCount](../FastLDMI/Audit/MarkedTrace/RunCount.lean)、
[ReplyCount](../FastLDMI/Audit/MarkedTrace/ReplyCount.lean) で照合します。
探索を一回行う [attempt_iff](../FastLDMI/Audit/MarkedTrace/Attempt.lean) は、
要求作成と応答の間に探索手続き `c.side.locate` の時間と前後一回ずつの格納を加算します。
`some` の枝は利得 `g` に関係なく実行されます。探索の失敗時にはタグと分岐を調べて既存の状態に 0 を添えて返します。

## 配列と価格

[execute](../FastLDMI/Audit/MarkedTrace/Execute.lean) の呼出し先以外の時間が `localTime` です。
固定部分 71 に、[load](../FastLDMI/Audit/MarkedTrace/Load.lean)、監視または交換の指示、
変更前後それぞれの `pay` の時間を加えます。
[Weights](../FastLDMI/Audit/MarkedTrace/Weights.lean) は重みと印を各位置で読み、減算と二回の倍加を行い、必要な位置だけ符号を反転します。
[Observe](../FastLDMI/Audit/MarkedTrace/Observe.lean) と [Forward](../FastLDMI/Audit/MarkedTrace/Forward.lean) は、
印の更新、価格の更新、選択された軸のマスクや対称差の構築を [要素単位の配列操作](../FastLDMI/Audit/Harvest/Array.lean) に展開します。
[Pivot](../FastLDMI/Audit/MarkedTrace/Pivot.lean) の `configured` では、二つの関数への参照は入口の選択とその保存だけです。
この二つの関数の本体は、同じピボット結果を用いて `execute` から呼び出され、その時間は呼出し先と `localTime` に分けて計上されます。
