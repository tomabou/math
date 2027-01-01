# 辞書の再構築で失効する残高

[FastLDMI.Refund](../FastLDMI/Refund.lean) に補足定理をまとめました。名前空間は
`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund` です。
ここでの「実費」は [Direct.step](../FastLDMI/Execution/Directory/Update.lean)
が実行した**辞書内部の基本操作列の長さ**です。呼び出し元のうち辞書以外の仕事は
各手続きの既存の費用をそのまま使います。

## 減算の二段階

更新前後の残高を $p,p'$、実費を $e$、辞書から呼び出し元への計上額を $b$、
更新時に使わずに失効した額を $w$ とします。
$[z]_+=\max(0,z)$ と書きます。

1. [Registry.budget](../FastLDMI/Blocking/Pipe/Tier/LiteRegistry.lean)
   の計上額は $b=[e+p'-p]_+$ です。
   [clips_iff](../FastLDMI/Audit/Refund/Split.lean) は $e+p'<p$ の必要十分条件を与えます。
   この場合は $b=0$ となり、残高の一部が失効します。
2. [Credit.settled](../FastLDMI/Blocking/Pipe/Tier/LiteCredit.lean)
   が評価する $b+p-p'$ は常に非負です。
   [settles_step](../FastLDMI/Audit/Refund/Split.lean) は、同じ入力で
   同じ命令を実行したときの値が $e+w$ に等しいことを示します。

[loss](../FastLDMI/Audit/Refund/Residue.lean) は表の長さ、再構築間隔、係数、更新前のカウンタ、
命令の種類から失効額を求めます。計上額や実行時間を読みません。
[shortfall](../FastLDMI/Audit/Refund/Split.lean) は結果が $[p-e-p']_+$ と等しいことを証明します。
失効額の記録は証明上の観測であり、実行中の分岐に使いません。

## 実費と失効の条件

$d$ を表の長さ、$I$ を再構築間隔、$T$ を `Room.term`、$a$ を前回再構築からの更新回数とします。
$0\le a<I$、$p=200Ta$ です。書込み後に $a+1=I$ なら再構築してカウンタを零にします。
[step_time](../FastLDMI/Audit/Refund/Cost.lean) と
[counter](../FastLDMI/Audit/Refund/Counter.lean) はこの実行から次の式を導きます。

| 命令 | 再構築のないときの実費 | 再構築するときの実費 |
| --- | ---: | ---: |
| `add` | $56$ | $139+33d$ |
| `fuse` | $122+8a$ | $205+8a+33d$ |

`find` は更新回数も残高も変えません。[query_exact](../FastLDMI/Execution/Directory/Query.lean)
が返答と実費を示します。

失効は **更新命令で $I\ge 2$ かつ $a+1=I$ のときに限って**発生します。
この場合、[Room の条件](../FastLDMI/Blocking/Pipe/Tier/LiteReserve.lean) から
$a\ge 1$、$T\ge9$、$d+1\le T(a+1)\le 2Ta$ です。
そのため $e\le205+8a+33d<200Ta=p$ となります。
[strictly_less と loss_pos](../FastLDMI/Audit/Refund/Residue.lean)、
[zero_on_reset](../FastLDMI/Audit/Refund/Split.lean) がこの場合分けを証明します。
$I=1$ では更新のたびに再構築しますが、更新前の残高は常に零で失効額も零です。

## 命令列全体

[history_eq と fresh_eq](../FastLDMI/Audit/Refund/History.lean) は任意の長さの命令列について、
返答列と最終状態を対応づけ、次の等式を与えます。初期化を含める場合は両辺に
同じ初期化実費が加わり、初期残高は零です。

$$
 \sum_i e_i + \sum_i w_i + p_{\rm end}
   = \sum_i b_i + p_{\rm start},\qquad
 \sum_i \operatorname{settled}_i = \sum_i e_i + \sum_i w_i .
$$

途中の残高だけが相殺されます。失効額は合計に残り、その後の操作に使えません。
[unspent_iff](../FastLDMI/Audit/Refund/Cadence.lean) は、精算額の総和が実費の総和を
上回ることと $I\ge2$ かつ「開始時の更新回数 $+$ この列の更新数 $\ge I$」が
同値であることを示します。途中で停止する場合にも成り立ちます。

## 実際の呼び出し元への接続

[meter_receipt](../FastLDMI/Audit/Refund/Meter.lean) は既存の `Credit.Meter` から
同じ表と料金に整合する辞書命令列の存在を示します。さらに実際の命令の引数を特定するため、
[Observe](../FastLDMI/Audit/Refund/Chips.lean) は `poll` と `take` が受け取る状態、
入力、返す状態、計上額を使って、次の二種類の装置から命令列を観測します。

* [sensor](../FastLDMI/Audit/Refund/Front.lean) は通知した二つのキーが異なる場合の併合を記録します。
* [desk](../FastLDMI/Audit/Refund/Desk.lean) は [受信](../FastLDMI/Audit/Refund/Receipt.lean)
  と [処理段階ごとの分岐](../FastLDMI/Audit/Refund/Render.lean) に従います。
  例えば二点目を加えるかどうかは一点目の処理結果を使って判定します。
  [探索時の読取り](../FastLDMI/Audit/Refund/Reads.lean) と
  [設置直後の条件付き併合](../FastLDMI/Audit/Refund/Flat.lean) も含みます。

[Observe.burst](../FastLDMI/Audit/Refund/Burst.lean) は任意の反復上限・入力で
`Hardware.runBurst` の命令をたどります。
[Observe.resumed](../FastLDMI/Audit/Refund/Observe.lean) は停止後に新しい入力やキャッシュを
使う二つの呼び出しをつなぎます。
[Batch.Paid.join](../FastLDMI/Audit/Refund/Payment.lean) でこの接続を繰り返せます。
[Observe.replay](../FastLDMI/Audit/Refund/Replay.lean) は最終再生の一行について同様の等式を与えます。
最後に出力した時点で終了する場合も含みます。

初期化を含めるには [Startup.probe と Startup.playback](../FastLDMI/Audit/Refund/Public.lean)
に [sensorStart または deskStart](../FastLDMI/Audit/Refund/Startup.lean) を指定します。
初期化を含む一回の `runBurst` または再生の一行について、

$$
 \text{辞書以外の費用} + \text{辞書の基本操作数} + \sum_i w_i
   = \text{元の初期化費用} + \text{元の実行費用}
$$

が成り立ちます。ここでは一つの装置とその表を追跡します。
複数装置の通信や候補の二分探索については [TIER.md](TIER.md) の証明が適用されます。
[Pairing.rawBurst](../FastLDMI/Audit/Pair/Burst.lean) の `poll` と `take` の費用には
内側の $b_i$ が含まれるので、[raw_balance](../FastLDMI/Audit/Pair/Exact.lean)
の等式だけから $w_i=0$ は導けません。
