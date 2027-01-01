# 候補の走査と価格の更新

[主定理](../FastLDMI/Main.lean) の `Movement.Bounded` は、試行と価格更新の内部をさらに分解したときの、結果の保存と費用の上界を与えます。[replayed_D25W](../FastLDMI/Statement.lean) は、この実行の出力と命令列の一意性、正当性、各命令の費用の正値性、総和の上界を直接述べた系です。

## どうやって費用を決めるか

[スカラー式](../FastLDMI/Movement/Scalar.lean) の `Code` に実行時間を渡す欄はありません。式 `p` と環境 `x` に対し、`run p x` が値と基本操作の列を同時に返します。添字が必要な式では添字も評価します。たとえば `read a i` は、参照を得る式と添字を得る式を実行し、その位置の一要素だけを読んで `fetch` を一件加えます。集合への所属判定では対応するビットを一つ読みます。

`test` は条件の値に従って一方の式だけを実行します。`cases` は選択型のタグを検査し、値が入っている場合はそれを後続の式に渡します。比較の対象はスカラーです。配列全体を比較する式も、外部から任意の関数を受け取って評価する構文もありません。このプログラムで配列として読む関数値は、入出力の表または先行する計算の表です。

[呼び出し記録](../FastLDMI/Movement/Routines.lean) の `Item` は基本操作一件または引数つきの `Routine` です。後者の三つの選択肢は短い区間の処理、長い区間の処理、距離表の更新です。`perform` はそれぞれ [ClosedCapsule.short と long](../FastLDMI/ClosedCapsule/Motion.lean)、[Sweep.doubled](../FastLDMI/Global/Grid/Doubled.lean) に引数を渡します。[issue](../FastLDMI/Movement/Record.lean) がその計算の値を返し、`ticks` が同じ手続きの同じ引数での費用を与えます。この和を証明中で取り出す際に、実行機械が手続きをもう一度実行する必要はありません。操作の列は実行の数学的な記録です。

## どの分岐でいくらかかるか

| 処理 | 証明で追える操作 |
| --- | --- |
| [上限の設定](../FastLDMI/Movement/Cap.lean) | [重みと価格の絶対値の和](../FastLDMI/Movement/Magnitude.lean) を一要素ずつ求めます。[候補の最小値](../FastLDMI/Movement/Minimum.lean) は空なら4操作、非空なら残りの列に加え、制御8操作と [一候補の評価](../FastLDMI/Movement/Update.lean) が最大22操作です。候補がないときには計算した和に1を足した値を使います。 |
| [幅の決定](../FastLDMI/Movement/Width.lean) | 上から順に $j^2$ と $d$ を比較します。返す値は $\min(j,\lfloor\sqrt d\rfloor)$ です。平方根の計算にはこの反復の時間がかかります。 |
| [試行の起動](../FastLDMI/Movement/Launch.lean) | 相手と対象の表を [有限プログラム](../FastLDMI/Execution/Steps/Micro.lean) で作り、マスク、[各価格の更新](../FastLDMI/Movement/Lift.lean)、[区間ごとの処理](../FastLDMI/Movement/Travel.lean) の順に渡します。[launch_fits](../FastLDMI/Movement/LaunchFits.lean) は返した距離と記憶状態が必要な二成分に一致することを示します。 |
| [試行距離の倍増](../FastLDMI/Movement/Seek.lean) | [一回の試行](../FastLDMI/Movement/Attempt.lean) では距離を二倍にしてから起動し、戻った符号付き距離を二で割ります。[seek_fits](../FastLDMI/Movement/SeekFits.lean) における一段の追加費用は、残り回数が零なら6以下、上限に達したら20以下、途中成功なら30以下、次の試行に進むなら40以下です。実行した各試行は別に加算されます。 |
| [距離の返却](../FastLDMI/Movement/Compute.lean) | 得られた距離を [一頂点ずつ書き出します](../FastLDMI/Movement/Broadcast.lean)。選択された頂点には距離、それ以外には零を書きます。 |
| [価格更新](../FastLDMI/Movement/Grid.lean) | [最初の該当頂点](../FastLDMI/Movement/First.lean) で止まり、その距離を使って試行し、更新後の記憶状態と距離表を返します。[raiseAll_fits](../FastLDMI/Movement/Raise.lean) は両方の結果と合計費用を扱います。 |
| [規模の判定](../FastLDMI/Movement/Threshold.lean) | 和を得た後の $128 M$ の乗算と比較、分岐を明示しています。一方の枝だけが各頂点の個数を求めます。 |
| [制約の復元](../FastLDMI/HarvestAudit.lean) | [run_exact](../FastLDMI/Audit/Harvest/Spec.lean) が `Harvest.Code.run` の値と時間を、[分岐・配列走査を含む処理](../FastLDMI/Audit/Harvest/Run.lean) の結果と基本操作数に同定します。`none` を返す場合も含みます。 |

## 全体の実行への接続

[table](../FastLDMI/Movement/Table.lean) は選んだ装置に対応する手続きを11種類の識別子ごとに指定します。[coverage](../FastLDMI/Movement/Coverage.lean) は、各手続きが受け取ることのできるすべての引数で、返り値の型と値が一致し、費用は増加せず、正の費用が零になることもないと示します。価格表の準備には [ClosedPricing](ClosedPricing.md)、個別照会と前進には [ClosedCapsule](ClosedCapsule.md)、大きい側の更新には [高水準の起動処理](../FastLDMI/Movement/High.lean) と [ClosedActions](ClosedActions.md) を使います。

[Receipt](../FastLDMI/Movement/Receipt.lean) は入力から一意に発行される [Roster の要求列](Roster.md) にこの結果を適用します。元の列を $r$、置き換え後を $l$ とすると、[refine_stream](../FastLDMI/Movement/Time.lean) は、両方が同じ順序で同じ制御、基本操作、手続きの返り値を観測すること、列の長さが等しいことと、次の等式を与えます。

$$
\sum_{i} \operatorname{ticks}(l_i) +
\sum_{i} \big(\operatorname{ticks}(r_i)-\operatorname{ticks}(l_i)\big)
= \sum_i \operatorname{ticks}(r_i).
$$

各差は非負です。差をアルゴリズムの出力の計算に使うことはありません。元の記録に対する上界から、[bounded](../FastLDMI/Movement/Bounded.lean) と [transfer](../FastLDMI/Movement/Transfer.lean) が同じ $C$ と $\varepsilon$ で最初の和に対する上界を導きます。この等式は命令ごとの費用を比較します。下位手続きにある償却費の内訳については [辞書の再構築で失効する残高](Refund.md) を参照してください。
