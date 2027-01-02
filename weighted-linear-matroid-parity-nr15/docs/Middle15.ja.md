# 中間帯での探索、観測と更新の償却

ここでは一つの重みの桁を処理する過程で、単点の数が中間帯に入ってから下位の処理に渡すまでを説明する。対応する構成は [Route.constructed](../NR15/Route/Build.lean)、一回の遷移は [Route.step](../NR15/Route/Step.lean)、その正当性は [Route.step_sound](../NR15/Route/Sound.lean) にある。以下ではこの遷移一回を「一日」と呼ぶ。計算のために持つデータと、正当性と計算量を証明するために付けるデータを区別することが重要になる。

## 記号

一桁の入力を $t$ とする。ここでの行数 $\rho$ は $t$ の行数である。元の入力の行数 $r$ に上界を戻す段階は桁の外側にある。

| 記号 | 意味 | 定義 |
|---|---|---|
| $R$ | $\lfloor\sqrt{\rho}\rfloor+1$ | [Study.radius](../NR15/Tier/StudyScale.lean) |
| $v$ | 現在の単点集合 $V.\mathrm{live}$ の濃度 | [Period](../NR15/Ages/Period.lean) |
| $w,h$ | 現在の期間の開始時の単点数と、経過した日数 | [Sheet](../NR15/Payments/Core.lean) |
| $s_x$ | $\lfloor R/x\rfloor+1$ | [Tail.side](../NR15/Flag/Fund.lean) |
| $X,Z$ | 配列に表示されている選択と、価格に反映された印 | [Ride.shadow](../NR15/Ride/Base.lean) |
| $K$ | 保留している部分も含めた論理上の選択 | [Anchor.Seat](../NR15/Anchor/Seat.lean) |
| $\Delta(X,Y)$ | 対称差の濃度 | [changed_card](../NR15/Flag/History.lean) |

この帯では、ある固定の $\nu$ について $v\leq \nu R$ が成り立つ。Lean の設計値 $a.n$ が $\nu$ であり、外部入力の列数 $n$ と区別する。継続条件は $v>\min(R,\lfloor\sqrt R\rfloor+1)$ である。終了後は元の処理へ接続できる表を出力する。

[Route.Row.pack](../NR15/Route/State.lean) は期間の数値、時計、階層化した表と通常の選択・印などを保持する。論理上の $K$ は `Route.Condition` のパラメータであり `pack` には入らない。[Anchor.Seat](../NR15/Anchor/Seat.lean) は、表が与える会計値を、$K$ と現在の価格・双対変数から定まる値に結び付ける。部分的な表示だけで交換を試し、正当性を論理上の $K$ と単点集合の組について主張できるのはこの不変条件による。両者の大きさは $2|K|+v=\rho$ を満たす。`Sheet` 全体を計算する操作も実行用プログラムには含めない。

## 一日の分岐

[Route.work](../NR15/Route/Action.lean) と [Route.work_sound](../NR15/Route/Sound.lean) を並べて読むと、各分岐が何を返すかを確認できる。

1. 最下層で直接の交換を試す。[Anchor.act](../NR15/Anchor/Act.lean) が成功時の交換と、失敗時の `Idle` を証明する。成功すれば単点数は二つ減る。選択が変わった場所でだけ印を合わせ、不要になった部分を刈り込む。[Route.landed](../NR15/Route/Test.lean) がこの分岐を閉じる。
2. 直接の交換ができず、特別な縮約条件が成立した場合は全体の表へ戻す。縮約後の新しい期間を開始する。[exception_day](../NR15/Anchor/SpecialDay.lean) ではこの費用 $R^3$ を、履歴の特別な縮約一回と結び付ける。
3. その他の場合は層を順に開いて、印を実際に価格へ反映する範囲を選ぶ。[Anchor.retry](../NR15/Tier/NlDay.lean) がこの処理を行い、[Concourse.followed](../NR15/Flag/FlowFollow.lean) で共通の双対更新を行う。最下層に戻ってもう一回だけ交換を試す。成功時は [Walked.win](../NR15/Route/Victory.lean) を使う。失敗時も、頂点数が減少したか、共通移動の量が $s_v^2$ に達したことが [Walked.rest](../NR15/Route/Second.lean) で使われる。

`Idle` は現在の印に対応する費用の下での探索枯渇を含む。[Opened.fresh](../NR15/Ages/Opened.lean) が観測後に必要な枯渇条件を移す。再探索の成功と失敗で得られる進捗の違いは [Opened.again と Opened.moved](../NR15/Ages/Opened.lean) が同じ `Advance` の形にまとめる。

## 表示と印の差を利用する理由

表示を $X$ から $Y$ に変えたとき、印を動かす候補は

$$C(X,Y,Z)=(X\triangle Y)\cap(Y\triangle Z)$$

である。所属を元に戻した場所では表示と印の不一致が一つ減る。直接の交換で印を $Z'$ に更新した後は

$$\Delta(X,Y)+\Delta(Y,Z')\leq\Delta(X,Z)+2\Delta(Z,Z')$$

となる。[Ages.completed](../NR15/Ages/Advance.lean) は各対についての恒等式を使ってこの不等式を導く。表示と印が異なるままの箇所を将来の費用に充てるため、ポテンシャルに $v\Delta(X,Z)$ を含める。

再探索時には、途中の表示を $J$、開き終えた時点を $Y$ とする。[Lookahead.Stable](../NR15/Flag/LookMarkCount.lean) は $X\triangle J$ と $J\triangle Y$ が交わらないことをいう。時計から定まる番号 $j$ に対し閾値は

$$T=R s_w^2 P^j.$$

$|C(X,J,Z)|>T$ の場合だけ、先に開いた範囲 $X\triangle J$ を観測する。[停止判定](../NR15/Flag/LookPay.lean) により、開いた後の候補総数 $|C(X,Y,Z)|$ が $f\max(T,|C(X,J,Z)|)$ 以下になる時点で止まる。[Anchor.glance](../NR15/Anchor/Glance.lean) は停止、開く層の深さ、表の有効性と実行費用を同時に与える。観測して価格の復元が必要な場合、実際に印が動く数を $\ell$ として $T\leq\ell$ を得る。この下界が [Quota.restore](../NR15/Terrain/Mark.lean) の仮定に使われる。

## 一日分の費用と三つの蓄積量

$k$ を一日中の表示の反転数の合計、$\ell$ を印の変更数の合計、$e$ を開いたときに処理した保存記録の費用単位とする。途中で変えて戻した対もそれぞれ数える。ここでは通常日の遷移の分だけを数える。期間の境界で一括して復元する処理は別途 $R^3$ に計上する。通常日の予算単位は [Route.tally](../NR15/Route/Ticket.lean) の

$$m=R^2s_w P^j+R\ell+vk+R^2 e$$

である。直接成功の場合、この式に $j=0$、$e=0$ を代入し、時計の配列は変えない。表の料金を掛ける前の数値で、実際の基本操作数への変換は後述する。

**表示の不一致。** $q=P^j$ と書く。次の単点数を $v'$ とすると、[Advance.bill](../NR15/Ages/Advance.lean) は

$$vk+v'\Delta(X',Z')\leq v\Delta(X,Z)
       +2(\nu+1) f\bigl(R^2s_v q+R\ell\bigr)$$

を与える。ここで $v'\leq v\leq v'+2$ である。期間中は $h\leq\lfloor w/4\rfloor$ であり、$v\leq w\leq v+2h\leq 2v$ が従う。したがって $s_w$ と $s_v$ の差は定数倍で吸収できる。

**時計。** 層数を $d_0$、先読み幅を $D$ とする。`Tenure.latest` は $c_i\geq P^i$ となった最大の $i$ に 1 を足した値を返し、そのような層がないときは 0 を返す。現在の時計でのこの値を $j_0$ とし、再探索では $j=j_0$ を使う。表示変更だけに高い層の費用を負わせる必要がないよう

$$S(c)=R^2 s_w P\sum_{i<d_0}c_i$$

を蓄える。再探索では $j\leq i$、$i+1\leq j+D$ の範囲で最後に開く層 $i$ を選ぶ。開く層は $0$ から $i$ までの $i+1$ 個である。[時計の更新](../NR15/Tier/NkDay.lean) では、添字が $i$ 未満の時計を消去し、残りには復元の有無に応じて $P^i$ または 0 を加える。その後で全時計に 1 を加える。[revise](../NR15/Tenure/Latest.lean) を二回適用した後の費用を評価する [Tenure.paid_both](../NR15/Tenure/Both.lean) は

$$R^2s_w P^j + S(c') \leq S(c)
       + \bigl(2+P d_0(1+P^D)\bigr)(R^2 s_w+R\ell)$$

を与える。$j>0$ なら、下位の時計を消去するだけで $P^j$ の項を支払える。更新の結果に課す $c'_i\leq 2P^i$ も同ファイルで確認できる。

**保存した記録。** 時計の配列とは別に階層の記録量 $E$ を数える。`Stack.Flow` は、処理後の総量に今回処理した量を足した値が、処理前の総量と今回追加した量の和以下であることを表す。[Stack.Flow.seq](../NR15/Flag/StackFlow.lean) により部分操作を合成すると

$$\sum_{i<d_0+2} E'_i+e\leq\sum_{i<d_0+2}E_i+d_0+3$$

となる。これに $R^2$ を掛けてポテンシャルに含める。[Stack.Pays](../NR15/Flag/StackPays.lean) はこの補正をした後の四つの場合をまとめている。

## 期間を閉じる費用

`Ages.credit` は表示の不一致に、期間の日数に比例する積立額を足す。`Ages.worth` はこれに係数付きの時計の蓄積量を加える。[Ages.fund](../NR15/Ages/Day.lean) が通常日の差分を評価し、[Payments.Bill](../NR15/Payments/Core.lean) が履歴の課金額へ変換する。実行時の料金に組み入れる直前のポテンシャルは

$$(d_0+5)\,\mathrm{worth}+ R^2\sum_{i<d_0+2}E_i$$

である。[Plan.stack](../NR15/Flag/StackPlan.lean) ではこれとその日の消費量を共通の分母で割る。自然数の切り捨ても [Bill.pays](../NR15/Payments/Core.lean) などで評価する。

* $h+1>\lfloor w/4\rfloor$ なら、通常日の後で期間を閉じる。日数に比例する積立額で全体の表の復元と再開の $R^3$ を支払う。[Transfer.endStart](../NR15/Route/Replant.lean) がこの場合である。
* 探索前に $j_0+D\geq d_0$ なら、先に期間を閉じ、$j_0=0$ の状態からその日を実行する。$R\leq P^{d_0}$ と蓄積済みの時計を使う。[Active.early](../NR15/Route/Early.lean) は新しい状態と次の一日を合成する不等式まで返す。
* 特別な縮約で新しい期間を開始する場合は、縮約回数についての既存の履歴評価を使う。[Payments.special](../NR15/Payments/Cases.lean) と `Stack.Pays.special` が担当する。

[期間を切り替える操作](../NR15/Boundary/Cycle.lean) では、単点集合、印、双対変数を固定したまま、論理上の選択 $K$ が変わることがある。時計と記録量を 0 にして表示を新しい選択に揃えても、印との不一致は残り得る。[Ages.restore](../NR15/Ages/Liquid.lean) と [再開始時の収支](../NR15/Ages/Reseed.lean) は、復元の費用 $R^3$ と次の期間の初期ポテンシャルを合わせて抑える。

上記の費用と進捗を合わせて全期間で和を取る。[MidExit](../NR15/Tier/MidExit.lean) の `paid` は $R^2$ と正規化後の費用の和を `capacity` で抑える。今回のループの係数は 1 であり、`capacity` は $1\,200\,000\,(\nu+2)R^3 L(\rho)$ となる。$L(x)=\lfloor\log_2(x+2)\rfloor$ とした。

## 基本操作数への変換

桁内の規模を $N_0=\mathrm{span}(t)$ とする。中間帯に許された指数の余裕を $2\delta$ とし、$0<2\delta\leq1/2$ とする。[Design.choose](../NR15/Tune/Depth.lean) で $D=2^{m_0}\geq4$、$256\leq\delta D$、$d_0=D^2$ を満たす固定値を選ぶ。ここでの $G$ は中間帯に固有の尺度である。$Y,P,G$ は [Design の定義](../NR15/Tune/Scale.lean) に従い、$P=Y^2$、$G=K_0P^{D+2}$、$f=G^{10}$ とする。実装で用いる規模は

$$N=100G^{10}N_0,\qquad H=G^5R,\qquad M_i=G^2 s_w Y^i.$$

各段階で表示の変更に必要な面積と層の幅を別々に評価する。[Quota.direct、Quota.split、Quota.common](../NR15/Terrain/Daily.lean)、[Quota.opening](../NR15/Terrain/Rush.lean)、[Quota.restore](../NR15/Terrain/Mark.lean) は、それぞれの複合操作の既証明の費用を一日分の `allot` の定数倍で抑える。費用を合わせる際には、層を開いた回数や反転数もそれぞれの証明に含まれる。[Route.paced_work](../NR15/Route/Work.lean) と [Route.paced_step](../NR15/Route/StepPace.lean) は実際に利用できる入力から分岐の判定と選ばれた側の出力を計算する。

`allot` は $m$ に基本単価を掛ける。[基本単価](../NR15/Tune/Rate.lean) は入力に依存しない係数を除くと
$$G^{100}\,\mathrm{major}(R)^\delta N_0 L(200N_0+\mathrm{major}(R))^{12}$$
である。[Plan.rate](../NR15/Payments/Fund.lean) は一日について、基本単価に $R^2+m$ を掛ける。[Plan.stack_part](../NR15/Flag/StackFund.lean) で切り捨てを処理し、正規化の分母まで戻すと必要な $G$ のべきは高々 113 である。[Design.saving](../NR15/Tune/Depth.lean) と [Design.pay](../NR15/Tune/Rate.lean) で

$$G^{113}\leq C_{\delta,\nu}\,\mathrm{major}(R)^\delta,\qquad
\mathrm{major}(R)=100 R^2$$

を用いる。従って基本単価に既に含まれる $\delta$ と合わせても、余裕は $2\delta$ に収まる。ここまでを [Route.stack_funded](../NR15/Tier/NvDay.lean) が `Funded (δ+δ) 13 a.n 1` にまとめる。13 と 1 は中間帯の予算と遅延読取りを制御する対数次数で、最終定理は全段階の対数次数をまとめて存在量化している。$R^3$ と $\mathrm{major}(R)^{2\delta}$ を掛ければ、行数に関する指数は $3/2+2\delta$ となる。

最後に [Spine.middle_band](../NR15/Spine/Finish.lean) が入口と出口の表変換を取り込む。`Score` や `Allowed` の証明、履歴上の選択 $K$ をプログラムに渡すことはない。実行可能な表だけから計算する証明を、同じ遷移についての償却評価に重ねたものが [Plan.Accounted](../NR15/Flag/StackPlan.lean) である。

