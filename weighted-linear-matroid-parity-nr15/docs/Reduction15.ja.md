# 一桁の指数を $3/2+\varepsilon$ まで下げる証明

[`NR15.weighted_linear_matroid_parity`](../NR15.lean#L22) は、体と $\varepsilon>0$ を固定すると、行数、列数、列の対分け、整数重みを問わず一つのプログラムが使えることを示す。返すのは、含まれる列が全て一次独立な対集合のうち重みの和が最大のものである。選ぶ対の個数に制約はなく、空集合も候補となる。主定理の階数条件と一次独立の同値は別ファイルの [`NR15.paired_rank_iff_linearIndependent`](../Independence15.lean#L15) にある。正の寸法での時間は

$$
 C n r^{3/2+\varepsilon} L(n+r)^d L(W),
 \qquad L(a)=\lfloor\log_2(a+2)\rfloor
$$

以下である。$C,d$ は入力に依存しない。ここで $r,n$ は元の行数と列数、$p=n/2$ が対の個数である。D15-v1 の $r\times 2n$ という表記では $n$ が対の個数だった。$W$ は絶対値の任意の上界で、プログラムに渡さない。

最外の処理では、整数の費用を上位の二進桁から一桁ずつ確定する。一桁の処理中に生じる小さな局所問題を以下では「子」と呼ぶ。既に得た一桁の算法で子を解くことで、親の行指数を改善する。指数を改善する段数は $\varepsilon$ を決めた時点で固定できる。D15-v1 の節との対応は次の通りである。

| D15-v1 の提案 | Lean で証明した形 |
|---|---|
| `proof/D15-joint.md` §5 の、子の寸法が小さくなることを使う帰納法 | [`Boot.improve`](../NR15/Boot/Reduce.lean#L37) で行指数を有限回改善する。多重対数の次数は改善のたびに増やせる。 |
| 同 §2 と §3 の面積と成功数の評価 (J1), (J2) | [`Cost.High.bounds`](../NR15/Cost/Prefix.lean#L129) が同じ桁の接頭部について、面積、印の変更回数、例外移動回数、成功上限の平方根和を同時に抑える。 |
| 同 §4 で $O(\sqrt r)$ 個の単点をまとめて扱う終盤 | [`Mid.assemble`](../NR15/Tier/MidEntry.lean#L55) が中間帯の終了を証明し、さらに狭い範囲を [`Late.Entry.arrival`](../NR15/Tier/PrimeRegime.lean#L60) が処理する。 |
| `proof/odd-fixed.ja.md`、`proof/weighted-tier.ja.md` の一始点の奇問題 | [`Deal.Cell.job`](../NR15/Tier/Cell.lean#L90) が既知の基底から子を作り、[`SignedTerminal.Solver`](../NR15/Tier/SignedTerminal.lean#L104) が全閾値に使う実現番号を返す。 |

## 1　帰納法の対象

### 一桁の入出力

[`Digit.Stage`](../NR15/Digit/Stage.lean#L16) は、現在の行列と費用 $c$ に、前の桁からの基底・表・価格などをまとめた `Carry` を添える。前の費用 $c_{\rm old}$ との関係は各対 $i$ について

$$
 0 \le 4c_i-2(c_{\rm old})_i \le 12.
$$

最外の桁における $c_{\rm old}$ は、[`Phase.old`](../NR53/Transition.lean#L12) で定める、前の桁での印を反映した費用である。この不等式や前の費用は正しさの証明で使う。実行時の [`Stage.input`](../NR15/Digit/Stage.lean#L44) は現在の入力と `Carry` の組である。以下では一桁の入力の行数と対の個数を $r_0,p_0$ と書く。

### 予算と読取り単価

桁内の [`NR53.Paced`](../NR53/DelayPaced.lean#L13) に対する費用は、二つの予算のうち第1の予算 $T$ で示す。一桁の [`Stage.bill`](../NR15/Digit/Stage.lean#L46) と [`Stage.limit`](../NR15/Digit/Stage.lean#L47) は

$$
 T=r_0^\sigma p_0 L(p_0+r_0)^k,\qquad Q=L(p_0+r_0)^{k'}
$$

である。$\sigma$ は行指数、$k,k'$ は多重対数の次数である。第2の予算 $Q$ は読取り時の追加料金を制御する。入力時の追加料金を $q$ とすると、入力に依存しない定数 $C_0,D_0$ が取れて、$B\ge q,\ B\ge D_0 Q$ なら [`MeteredAt`](../NR53/DelayPaced.lean#L10) が出口の追加料金を $B$ 以下、実際の操作数を $C_0 T(1+B)$ 以下に抑える。[`Paced.seq`](../NR53/DelayWire.lean#L25) による逐次合成では両方に共通の上界 $B$ を使い、定数 $C_0,D_0$ をそれぞれ加える。反復では [`Paced.amortized`](../NR53/DelayLoop.lean#L34) が各回の第1予算を足す間、同じ読取り料金の上界を保つ。最外では $q=0$ なので $B=D_0Q$ とでき、§7 で $1+B$ を多重対数に吸収する。

桁の内部では補助対を $u$ 個加え、

$$
 \rho=r_0+2u,\qquad P=p_0+u
$$

を使う。[`Stage.bounds`](../NR15/Digit/Stage.lean#L64) が $r_0\le 2p_0$、$\rho\le 6r_0$、$P\le 6p_0$ を示す。これらは前の完全選択がある桁内の関係である。元の入力の縦横比は自由である。

桁の途中では、選んだ対 $B$ の列を、行番号の集合 $I$ に対応する単位列で補って基底を作る。この条件が [`NR53.Completed`](../NR53/Completion.lean#L19) で、$2|B|+|I|=\rho$ である。補った単位列を「単点」と呼ぶ。$I=\varnothing$ になれば対だけで基底ができる。

固定した対費用 $w$ と価格 $D$ のもとで、$(B,I)$ から $(J,S)$ に移る場合を考える。[`NR53.Tight`](../NR53/Prices.lean#L148) は $(J,S)$ も基底を与え、$S\subseteq I$ で、次の等式が成り立つことを表す。

$$
 \sum_{i\in J}w_i-\sum_{i\in B}w_i
 =\sum_{x\in I\setminus S}D.\mathrm{price}_x.
$$

この式を [`slack_formula`](../NR53/Prices.lean#L154) で得る。[`NR53.Feasible`](../NR53/Prices.lean#L142) が成り立つ状態では、左辺から右辺を引いた値には非負の下界がある。この差が零の交換を以下では「同点」と呼ぶ。

### 子に渡す情報

[`Boot.Proven`](../NR15/Boot/Base.lean#L19) の中身は、指数 $\sigma$ の [`Digit.Passes`](../NR15/Digit/Stage.lean#L124) と、同じ桁処理に対する [`Tier.Study.Record`](../NR15/Tier/StudyRecord.lean#L38) である。

- `Passes` が次の `Carry` の正しさと計算費用を保証する。
- `Record.eq` は最終状態からまとめ直した値がその `Carry` と一致することを、`Record.paid` は最終状態の表を取得する費用を保証する。どの印を付けても最安の完全選択が一意である入力では、`Record.completed` が単点が尽きたことと、復元に必要な表の条件を保証する。

[`Root.High.enter`](../NR15/Root/HxConclude.lean#L25) が `Passes` と `Record` を分け、後者から一始点の計算を作って両方を上位帯に渡す。親の一桁が終わると [`Late.Entry.available`](../NR15/Tier/PrimeRegime.lean#L70) によって同じ二つの保証を再び得る。

## 2　行指数の反復

改善の段数を $j$ とし、時間式の対数の次数 $d$ と区別する。[`Cost.beta`](../NR15/Cost/Exponent.lean#L20) と [`Cost.cutoff`](../NR15/Cost/Exponent.lean#L24) の値を $\beta_j,a_j$ と書くと、

$$
 \beta_0=2,\qquad a_j=\frac{3}{2\beta_j},\qquad
 \beta_{j+1}=\frac52-a_j=1+a_j(\beta_j-1).
$$

$5/2-a_j$ は大きい部分を親で処理する際の指数、$1+a_j(\beta_j-1)$ は小さい部分の子を合計した際の指数である。[`cutoff_equilibrium`](../NR15/Cost/Exponent.lean#L74) が $a_j\beta_j=3/2$ を示す。二つの指数の一致が [`beta_nonrecursive`](../NR15/Cost/Exponent.lean#L86) と [`beta_recursive`](../NR15/Cost/Exponent.lean#L93) である。たとえば最初の二回で $\beta_1=7/4$、$\beta_2=23/14$ となる。

実際に使う子の指数 $\sigma$ は $\beta_j$ より大きくてもよく、[`Boot.Safe`](../NR15/Boot/Gate.lean#L13) が要求するのは

$$
 \beta_j\le \sigma,\qquad a_j(\sigma-\beta_j)<\mu
$$

である。[`Route.constructed`](../NR15/Route/Build.lean#L14) と [`Spine.middle_band`](../NR15/Spine/Finish.lean#L22) により中間帯の計算が用意できるので、[`Mid.Solved.lift`](../NR15/Bridge/Join.lean#L28) を適用できる。この条件で `Proven F σ` から `Proven F (beta (j+1) + μ)` が得られる。これを二段階で使う。

1. [`Boot.base`](../NR15/Boot/Base.lean#L22) は最初から終盤の処理を使い、指数 $7$ の算法を構成する。これは帰納を開始するための粗い上界である。まず [`Boot.lower`](../NR15/Boot/Reduce.lean#L15) で $j=0$ に固定し、任意の $s\ge 2$ について子を $\sigma=s+1/8$、余裕を $\mu=s-7/4$ とする。$a_0=3/4$ なので $a_0(\sigma-2)<\mu$ となり、親の指数は $s$ である。[`Boot.square`](../NR15/Boot/Reduce.lean#L25) はこの $1/8$ の改善を 40 回繰り返し、指数 $2$ に到達する。
2. 次に、任意の $\mu>0$ に対し $\sigma=\beta_j+\mu/2$ を使う。$a_j\le 1$ から上の狭義不等式が成り立つ。[`beta_upper`](../NR15/Cost/Exponent.lean#L53) の $\beta_j\le3/2+1/(j+2)$ を使い、[`Cost.depth`](../NR15/Cost/Exponent.lean#L108) で $\beta_j<3/2+\varepsilon$ となる有限の $j$ を選び、[`Cost.improve`](../NR15/Cost/Exponent.lean#L117) が差 $3/2+\varepsilon-\beta_j>0$ を最後の余裕に使う。

補足として、[`beta_explicit`](../NR15/Cost/Exponent.lean#L97) は閉じた式 $\beta_j=3/2+1/(4(3/2)^j-2)$ も与える。上の有限回の改善には粗い上界だけで十分である。各段で増える多重対数の次数も有限である。幅に由来する $L(n+r)^d$ は主定理に残る。D15-v1 `proof/D15-joint.md` §5 の末尾は幅に依存する対数の除去まで提案している。今回の定理の評価にはその除去を使わない。

## 3　単点数で決まる三つの範囲

[中間帯の説明](Middle15.ja.md) に合わせ、未消費の単点数を $v$、[`Study.radius`](../NR15/Tier/StudyScale.lean#L12) を $R$ と書く。[`Mid.cutoff`](../NR15/Tier/MidFund.lean#L18) を $b$ と置く。

$$
 R=\lfloor\sqrt{\rho}\rfloor+1,\qquad
 b=\min(R,\lfloor\sqrt R\rfloor+1),\qquad
 \rho\le R^2\le 4\rho,\qquad R\le b^2\le 4R.
$$

### 上位帯

[`Helm.first`](../NR15/Root/HtPlan.lean#L134) は桁の初期価格で成功上限 $G=1$ から始める。その後、[`Engine.helm`](../NR15/Root/HxBoard.lean#L122) と [`Helm.go`](../NR15/Root/HtPlan.lean#L185) が $v>4096R$ の間だけ次の価格へ進める。通常の共通移動では $G=1$ から再開し、規則 3 に対応する例外移動では $G=\rho$ の一回で処理する。分岐は [`Glide.limit`](../NR15/Root/HighMenu.lean#L30)、移動の正当性は [`Glide.action`](../NR15/Root/HighAction.lean#L38) にある。

固定価格での応答 [`Root.Capped`](../NR15/Root/Capped.lean#L30) は、$g\le G$ 回の成功で単点を $2g$ 個消費する。[`Capped.gain`](../NR15/Root/Capped.lean#L37) により一回の成功で選択する対は差し引き一つ増えるが、入れ替わる対は多数あり得る。交換前後の選択を $B,J$、残る単点の集合を $S$ とする。

- [`FixedMax`](../NR15/Root/Observation.lean#L123) は $S$ を固定したまま、同価格で実反転集合 $B\mathbin{\triangle}J$ を真に拡大できないことを表す。
- $g<G$ のときは [`Closed`](../NR15/Root/Observation.lean#L127) も成り立つ。同価格でこの実反転集合を含む解を保ちながら、$S$ をさらに減らすことができない。$\rho\le 2G$ のときも [`Capped.all`](../NR15/Root/Capped.lean#L45) が同じ結論を与える。

上限まで成功し、かつ $2G<\rho$ なら、同じ価格で次の上限を $2G$ にする。[`System.Chain`](../NR15/Root/HtChain.lean#L25) がこの停止条件を記録し、[`System.result`](../NR15/Root/HtSweep.lean#L27) が実際の反復と照合する。

D15-v1 `proof/D15-joint.md` §2 では区間ごとに観測記録を初期化して整数の印を増減する。Lean では [`Stage.charge`](../NR15/Digit/Stage.lean#L48) と [`Extra.pay`](../NR53/Extension.lean#L48) により、補助対での費用を零として $c$ を拡張する。既存の [`markedCost`](../NR53/Observe.lean#L11) を使い、印の集合 $Z$ に対して費用は $4c_i-4\mathbf{1}_{i\in Z}$ である。上位帯で交換の結果を確定するたびに、$B\mathbin{\triangle}J$ の印を新しい所属に揃える。[`after_iff`](../NR15/Root/Observation.lean#L131) が観測後の同点を観測前の包含条件で特徴付ける。[`Rounds.commit`](../NR15/Root/Rounds.lean#L96) は、同価格で処理した全試行の反転数の和が印の追加と削除の合計に等しく、処理後は単点を変えない非自明な同点も、追加で消費できる同点も残らないことを示す。

### 中間帯と終盤

[`Guard.Link.exit`](../NR15/Root/HtPlan.lean#L446) が [`Summit.Exit`](../NR15/Summit/Exit.lean#L17) にまとめるのは $v\le4096R$ という上界と、整形した表、桁初めからの履歴、同価格の処理を終えたという保証である。[`Mid.large`](../NR15/Tier/MidClock.lean#L29) は $v>b$ の間だけ中間帯の処理を続ける。[`Mid.Engine.final`](../NR15/Tier/MidExit.lean#L35) が、$v\le b$ と [`Station.Starts`](../NR15/Flag/Journey.lean#L23) の履歴・表の条件までを証明する。中間帯で保留した交換の扱いと費用は [中間帯の探索と更新](Middle15.ja.md) にまとめている。

以後は [`Station.close`](../NR15/Flag/Journey.lean#L42) を使う。[`Mid.round`](../NR15/Tier/MidFund.lean#L28) の $b^2\le 4R$ により、[`Mid.assemble`](../NR15/Tier/MidEntry.lean#L55) は終盤に渡す `excess` を定数 $4$ にできる。[`Starts.finished`](../NR15/Flag/Journey.lean#L154) が $50000R L(\rho)+1$ 回の反復内で単点が尽きることを保証する。空になった後の処理は状態を変えない。

[`Study.span`](../NR15/Tier/StudyInvoice.lean#L17) を $N_0=20(P+\rho)$ と書くと、[`Station.allowance`](../NR15/Flag/Fuel.lean#L15) と [`Station.rate`](../NR15/Flag/Meter.lean#L15) が終盤に割り当てる額は

$$
 6\cdot 10^{12}(100R^2)^\delta R^2 N_0
 (50000R L(\rho)+1)\,L(200N_0)^6.
$$

$R^3=O(\rho^{3/2})$ なので、[`Late.bound`](../NR15/Tier/PrimeBound.lean#L39) と [`Late.cost`](../NR15/Tier/PrimeScaled.lean#L25) がこれを一桁の目標額に収める。親の指数を $\sigma'>3/2$ とすると、[`Mid.Solved.exit`](../NR15/Bridge/Join.lean#L20) は中間帯に $\min(\sigma'-3/2,1/2)$ の余裕を、[`Late.Entry.available`](../NR15/Tier/PrimeRegime.lean#L70) は終盤に $\sigma'-3/2$ の余裕 $\delta$ を使う。各帯の予算を親の一桁の予算に合わせ、§1 の逐次合成を使う。

## 4　上位帯の試行を一桁分にまとめる

上限列を $\mathcal G$ とし、[`Snapshot.Action`](../NR53/Prefix.lean#L29) に沿って、共通移動のたびにその時点の単点数と移動幅の積を足したものを $A$、印の追加と削除の合計を $K$、例外移動の回数を $E$ とする。成功せずに終わる最後の試行も上限列に含める。

一つの通常価格で単点数が $v$ から $w$ に減ったとする。倍増列について [`Doubles.bounds`](../NR15/Cost/Visits.lean#L111) が $\sum\sqrt G\le4\sqrt{1+v-w}$ を与える。さらに $H_i=\sum_{k=1}^i1/k$、$h=\sqrt{\rho}$ と置くと、[`Doubles.visit`](../NR15/Cost/Visits.lean#L127) は $v\ge h>0$ を使って

$$
 \sum_{\text{この価格の }G}\sqrt G
 \le 8v/h+4h(H_v-H_w)
$$

を示す。右辺の第一項は直前の共通移動の面積で払える。第二項は価格をまたいで足すと中間の調和数が相殺される。初回と例外移動は別に数える。これが D15-v1 の (J2) に対応する評価である。

[`Cost.High.potential`](../NR15/Cost/Prefix.lean#L82) と [`Cost.High.bounds`](../NR15/Cost/Prefix.lean#L129) に [`Stage.gap`](../NR15/Digit/Stage.lean#L105) などの桁初めの条件を入れると

$$
 \sum_{G\in\mathcal G}\sqrt G\le 120116\sqrt{\rho}\,L(\rho),\qquad
 A+K\le15000\rho L(\rho),\qquad E\le96L(\rho)
$$

となる。$\mathcal G$ は重複も数える列である。次節以降では、この評価で合計できる形に一試行の費用を分ける。

## 5　小さい部分で使う奇問題

### 「全閾値の旗」とは何か

D15-v1 の `proof/weighted-tier.ja.md` §1 で必要なのは、反転数の下限を変えたときの候補列の張る空間である。反転集合 $V$ に対する応答を $u_V$ とする。[`Tier.Tiers`](../NR15/Tier/Threshold.lean#L19) は、実在するラベル $V_i$ に対して、列族 $(u_{V_i})_i$ が一次独立で、**同じ列族**が全ての閾値 $s$ について

$$
 \operatorname{span}\{u_{V_i}: |V_i|\ge s\}
 =\operatorname{span}\{u_V: |V|\ge s\}
$$

を満たすと定義する。これにより、どの列にどの実反転が対応するかも分かる。ここでの $u_V$ は [`Deal.Screen`](../NR15/Tier/Screen.lean#L30) の `raw V` である。D15-v1 の (O1) で始点成分を除いた出力では空選択に零を対応させる。Lean の局所表は一つのスカラー成分も保持し、空選択をその単位元に、空でない選択を腕の成分に対応させる。

### 偶数行の入力と一つの試験列

D15-v1 の `proof/odd-fixed.ja.md` (O1) は黒軸が $b_\star$ 個のときに $2b_\star+1$ 行の補助行列を作る。Lean では、合法な選択の応答が固定した線形写像で元の応答の非零倍に移ることを [`Ordinary.reduction`](../NR15/Tier/Odd.lean#L112) が、条件を破った選択の応答が零に移ることを [`Ordinary.invalid`](../NR15/Tier/Odd.lean#L86) が証明する。[`Builder.whole_ratio`](../NR15/Tier/Scalar.lean#L40) と [`Builder.ticket_greedy`](../NR15/Tier/FullProfile.lean#L37) が非零倍の違いを許して実現番号を移す。[`Positive.profile`](../NR15/Tier/FaceProfile.lean#L26) が、この対応を実際の疎な表の正しさに使う。

桁処理を呼ぶときの表現は次の通りである。[`Deal.Hand`](../NR15/Tier/Deal.lean#L15) の局所問題を $p_c$ 対とし、基底側の対を $b_0$ 個とする。行数は $r_c=2b_0$ で、先頭 $2b_0$ 列が単位行列である。[`Deal.scene`](../NR15/Tier/Faces.lean#L16) では、この表の行が (O1) の黒軸に当たるため $b_\star=r_c$ である。基底を $B$、交換を表す交代行列を $C$、一方の色だけに台を持つ試験列を $f$ とする。[`Screen.strict`](../NR15/Tier/Screen.lean#L47) は、空でない反転で主部が正則なものの費用増分が正であることを示す。これから [`Screen.unique`](../NR15/Tier/Screen.lean#L63) が $B$ の最安性と一意性を導き、[`Site.positive`](../NR15/Tier/Positive.lean#L67) が試験列の色の条件と一緒にまとめる。この一意性は局所問題に対する結論であり、元の入力には同点があってよい。[`SignedTerminal.Job`](../NR15/Tier/SignedTerminal.lean#L67) の実行入力はこの局所問題、既存の `Carry`、試験列である。

$V$ の全ての対の両端を $D(V)$ と置く。[`Test.check`](../NR15/Tier/SignedTerminal.lean#L51) は [`Skew.border`](../NR53/TestPair.lean#L18) を始点と $D(V)$ に制限した次の奇数次行列の核を使う。

$$
 \begin{pmatrix}
  0 & f_{D(V)}^{\mathsf T}\\
  -f_{D(V)} & C[D(V),D(V)]
 \end{pmatrix}.
$$

[`padded`](../NR15/Tier/Principal.lean#L12) は範囲外の座標を零とする。[`Response`](../NR15/Tier/Response.lean#L23) は、核が一次元ならその非零な生成元、それ以外なら零を表す。各列に非零スカラーを掛けても、先行する列の張る空間に入るかの判定は変わらない。これが符号付き余因子の規格化を固定しなくてよい理由である。零行の局所問題は [`Cell.basic`](../NR15/Tier/Cell.lean#L56) が直接処理する。

### 費用順と反転数順を両立させる

子の元の費用を $c$、$C_c(X)=\sum_{i\in X}c_i$ と書く。[`Shift.Task.adjusted`](../NR15/Tier/ShiftTask.lean#L48) は

$$
 c'_i=4(r_c+1)c_i+
 \begin{cases}1&i\in B,\\-1&i\notin B\end{cases}
$$

を用いる。差を取ると [`Shift.Task.flips`](../NR15/Tier/ShiftOrder.lean#L25) により

$$
 C_{c'}(B\mathbin{\triangle}V)-C_{c'}(B)
 =4(r_c+1)\bigl(C_c(B\mathbin{\triangle}V)-C_c(B)\bigr)-|V|.
$$

したがって同じ元費用であれば、反転数の多いものが先である。最初の補正後は倍加を繰り返す。子の桁数は $L(r_c)+2$、最終の拡大倍数は $2^{L(r_c)+1}>r_c+2$ である。[`odd_count`](../NR15/Tier/OddCapacity.lean#L47) が非零の応答について $|V|\le2(r_c+1)$、$|B\mathbin{\triangle}V|\le r_c+2$ を保証し、[`Shift.Task.refine_order`](../NR15/Tier/ShiftOrder.lean#L59) と [`Positive.refine`](../NR15/Tier/OddOrder.lean#L27) が、最終の印によってこの二段階の順序が逆転しないことを示す。[`Job.stable`](../NR15/Tier/SignedTerminal.lean#L83) は子の処理後の基底が $B$ と一致することを保証する。さらに [`Record.strict`](../NR15/Tier/StudyCycle.lean#L33) と [`Record.stationary`](../NR15/Tier/StudyCycle.lean#L40) は各桁でこの一意性と基底が保たれることを示す。対ごとの座標は変わり得るため、[`Record.exact_all`](../NR15/Tier/StudyCycle.lean#L66) が同じ座標変換による表と試験列の対応を追う。

この桁数は親の $W$ に依存しない。[`Study.Record.pay_final`](../NR15/Tier/StudyMileage.lean#L54) では [`Shift.Task.length_bound`](../NR15/Tier/ShiftPay.lean#L19) の $L(r_c)+2\le3L(p_c+r_c)$ を使い、$p_c+r_c$ に対する対数の次数を一つ増やす。

### 子から実反転集合を受け取る

[`SignedTerminal.Test.Correct`](../NR15/Tier/SignedTerminal.lean#L54) が保証するのは、費用順を細分した共通の順序で、先行する応答の張る空間を広げるラベルの集合である。この集合を [`greedy`](../NR15/Tier/Threshold.lean#L81) と呼ぶ。[`Study.motion`](../NR15/Tier/StudyMotion.lean#L32) と [`Record.delivered`](../NR15/Tier/StudyDelivered.lean#L25) が、子の最後の表と変換後の試験列を使って一始点の移動を行う。[`Study.Record.via`](../NR15/Tier/StudyTerminal.lean#L28) と [`Summit.terminal`](../NR15/Flag/SummitSigned.lean#L36) がこの終端計算を構成する。移動は [`Study.motion_rate`](../NR15/Tier/StudyMotion.lean#L19)、その後の表の処理は [`Summit.global_rate`](../NR15/Flag/SummitRate.lean#L31) により、どちらも子の指数 $\sigma>3/2$ で払える。

同額の場合の順序の証明では [`Study.Radix.key`](../NR15/Tier/StudyPrice.lean#L16) という大きな整数が現れる。これは [`Endpoint.extract`](../NR15/Tier/StudyExtract.lean#L26) で存在を証明する共通の順序を記述するための数である。実際に返す [`SignedTerminal.Output`](../NR15/Tier/SignedTerminal.lean#L39) は各ラベルを対番号列 [`Ids`](../NR53/ScanIds.lean#L9) で表したリストである。計算費用を証明する [`Summit.pay`](../NR15/Flag/SummitSigned.lean#L20) の入出力にも、この整数は含まれない。実現間の順序関係 [`Higher`](../NR15/Flag/OrderedRated.lean#L18) は、両方に共通する要素を除いたときの最大の順位で表される。[基本操作の検査](Cost15.ja.md) に実行時の整数操作の点検方法がある。

[`Screen.displayed`](../NR15/Tier/OddTiers.lean#L20) が等号部分への射影後も全閾値の条件を示す。[`Screen.tiers`](../NR15/Tier/Display.lean#L111) がこの条件を元の応答に戻し、[`Cell.produced`](../NR15/Tier/Cell.lean#L68) が局所問題の結果をまとめる。[`Cell.Result`](../NR15/Tier/Cell.lean#L45) によると、局所的なラベルは $2p_c$ 個、各ラベルに保存する番号は高々 $2r_c+2$ 個である。空でないラベルについて応答を非零倍まで読み出せる。全候補の部分集合を順に列挙する処理はない。

## 6　子の費用を親の一試行に収める

### 三通りの閾値

上位帯の [`High.high`](../NR15/Root/HighSize.lean#L15) と [`High.wide`](../NR15/Root/HighSize.lean#L14) は

$$
 U=2^{20}(\rho+1),\qquad N=2^{20}(P+\rho+1)
$$

である。$U$ を使う場所で Lean の局所変数名が `R` となっていることがある。ここまでの $R=\lfloor\sqrt\rho\rfloor+1$ とは別の量である。$1\le G\le\rho$ に対して、[`Trial.gate`](../NR15/Root/HxTrial.lean#L32) が使う [`Cost.selectGate`](../NR15/Cost/Gate.lean#L22) は次の整数 $T$ である。

$$
 T=\begin{cases}
 0 & G^8<U,\\
 \lfloor\sqrt U\rfloor & G^8\ge U,\ G^5<U,\\
 \left\lfloor\min\{\sqrt{UG},U^{a_j}\}\right\rfloor & G^5\ge U.
 \end{cases}
$$

三つの領域の区切りは D15-v1 `proof/D15-joint.md` §5 の $1/8,1/5$ に対応する。大きい領域の上限は、D15-v1 の $r^{1-\eta}$ に代わり、その段の子の指数に合わせた $U^{a_j}$ である。大きい領域では、候補の整数 $z\le U$ と固定有理数 $a_j=u_j/v_j$ に対して、$z^2\le UG$、$z^{v_j}\le U^{u_j}$ を判定する。[`le_gate`](../NR15/Cost/Gate.lean#L56) と [`le_cut`](../NR15/Cost/Gate.lean#L94) がこの表現を裏付け、[`paid_selectGate`](../NR15/Cost/Gate.lean#L43) が走査の費用を含める。中間の領域では $G$ の代わりに $1$ を用いる。[`cutoff_lower`](../NR15/Cost/Exponent.lean#L82) により $a_j\ge 3/4>1/2$ なので、ここでは $z^2\le U$ が決め手になる。

### 子の幅と対数因子

[`Narrow.Small`](../NR15/Tier/Narrow.lean#L26) の条件は局所行数 $r_c\le T$ である。[`Desk.sum_payload`](../NR15/Tier/MarketCharge.lean#L35) の要点は、実対を担当箇所に振り分けた後、全箇所の対の個数の和が $P$ になることである。各箇所 $i$ の対の個数を $p_i$ とすると、[`Narrow.allot`](../NR15/Tier/NarrowBudget.lean#L19) は一律の単価 $\lambda$ に対して $\lambda(p_i+1)$ である。$1$ はその箇所を走査するために加える。[`Narrow.cover`](../NR15/Tier/NarrowBudget.lean#L61) により、閾値以下の箇所の局所計算の費用は $31795\lambda(p_i+1)$ 以下である。[`Narrow.allot_sum`](../NR15/Tier/NarrowBudget.lean#L55) では、空の箇所も含む全番地数を $m$ として和 $\lambda(P+m)$ を抑える。[`Sight.pay_vault`](../NR15/Tier/VfCells.lean#L65) がこれを局所計算を繰り返すプログラムに適用する。

[`Narrow.adjust`](../NR15/Tier/NarrowScale.lean#L73) で寸法を戻した [`Narrow.tariff`](../NR15/Tier/NarrowScale.lean#L17) は、定数倍を除いて

$$
 (T^\sigma+r_0)\,p_0\,L(p_0+r_0)^k
$$

である。$r_0p_0$ の項には表を読む費用があり、閾値 $T=0$ でもこの費用を確保している。

### 行指数の釣合い

一試行の行数に由来する因子 [`Cost.rootRate`](../NR15/Cost/Call.lean#L35) を

$$
 Q_j(\mu,U,G)=U^{\beta_{j+1}-1/2+\mu}\sqrt G
              =U^{2-a_j+\mu}\sqrt G
$$

と書く。$T>0$ なら、$T\le\sqrt{UG}$ と $T\le U^{a_j}$ を別々の因子に適用して

$$
 \begin{aligned}
 T^\sigma
 &=T\,T^{\beta_j-1}\,T^{\sigma-\beta_j}\\
 &\le\sqrt{UG}\ U^{a_j(\beta_j-1)} U^{a_j(\sigma-\beta_j)}
 \le Q_j(\mu,U,G)
 \end{aligned}
$$

を得る。最後に §2 の `Safe` の条件を使った。[`Boot.Safe.rate`](../NR15/Boot/Gate.lean#L27) は零の場合を含めて証明し、[`BandCost.Guarded.narrow`](../NR15/Tier/MixSafe.lean#L19) は上の `tariff` を $2N Q_j(\mu,U,G)L(N)^k$ 以下にする。

### なぜ子が反転数を返すのか

一つの試行で反転した実対の個数を $k_G$ と書く。一つの試行の途中で同じ箇所の候補を何回も交換することがある。小さい箇所での変更回数を $k_G$ で抑えるために §5 の旗が役立つ。

[`Hybrid.mass`](../NR15/Tier/MixMass.lean#L19) は各箇所の局所行数 $r_c$ である。質量が $T$ 以下の箇所の集合を $H$ とする。[`Desk.candidates`](../NR15/Tier/MarketVector.lean#L81) が旗から実現番号つきの候補を作り、[`Hybrid.chosen`](../NR15/Tier/MixChoice.lean#L35) はこれを他の箇所の候補と合わせる。[`Slots.Dictionary`](../NR15/Root/Dictionary.lean#L27) は各対の担当箇所を定め、ある候補の反転集合を真に含む局所集合の応答を、より順位の高い候補の線形結合で表せることを要求する。[`Hybrid.weights`](../NR15/Tier/MixMass.lean#L21) により、$H$ の候補の順位は反転集合の濃度そのものである。

[`Slots.Walk`](../NR15/Root/Movement.lean#L48) に沿った候補変更の延べ回数を、$H$ 内では $z$、全体では $Z$ と書く。一回以上変更した箇所の個数を $i_0$、成功回数を $g\le G$ とする。[`Weak.changed`](../NR15/Root/Movement.lean#L27) により変更のたびに順位が厳密に増える。最後に各箇所が持つ実反転集合は互いに素である。したがって [`Walk.charged`](../NR15/Root/Movement.lean#L90)、[`Walk.weighted`](../NR15/Root/Movement.lean#L102)、[`Walk.volume`](../NR15/Root/Movement.lean#L81) はそれぞれ

$$
 i_0\le k_G,\qquad z\le k_G,\qquad Z\le z+g\,|H^{\mathrm c}|
$$

を与える。特に $z$ では、同じ箇所を何度使っても最終の反転数だけで払える。

$G^5\ge U$ の領域では、質量の和が $C_0U$ 以下なら、質量が $T$ を超える箇所は高々 $C_0U/T$ 個である。[`Slots.heavy_charge`](../NR15/Root/RC2.lean#L29) が [`Cost.big_charge`](../NR15/Cost/Call.lean#L82) を使って

$$
 \sqrt U\,G\,\#\{\text{質量が }T\text{ を超える箇所}\}
 \le 4C_0 Q_j(0,U,G)
$$

を示す。ここに $2-a_j$ が現れる。[`Consumption.plan`](../NR15/Root/ConsumptionSetup.lean#L41) が保証する [`Phase.Plan`](../NR15/Root/PhasePlan.lean#L73) には $16\sum r_c\le U$ が含まれるので、$C_0=1$ でよい。[`Slots.rc3`](../NR15/Root/RC2.lean#L62) によって

$$
 U\sqrt G+\sqrt U\,Z\le 5 Q_j(0,U,G)+\sqrt U\,k_G
$$

となる。[`Phase.advanceWeight`](../NR15/Root/PhaseCharge.lean#L58) が使う [`Mileage.count`](../NR15/Root/MileageBudget.lean#L26) は、三領域で順に $0,z,2Z+2g$ を返す。[`Phase.allowance`](../NR15/Root/PhasePlan.lean#L49) はこの量と $i_0,g$ から決まる処理量を評価し、[`Board.Solve.run`](../NR15/Root/SolveRun.lean#L59) が探索の費用を $N L(N)^{15}U^\mu (Q_j(0,U,G)+\sqrt U\,k_G)$ の定数倍以内にする。

三領域の矩形計算には、[`BandCost.angle`](../NR15/Tier/MixAngle.lean#L19) が順に $\theta=0,1/2,(1+\log_U G)/2$ を割り当てる。[`exp_bound`](../NR15/Tier/MixAngle.lean#L64) の $U^{\theta^2/4}\le\sqrt G$ により、[`BandCost.contact`](../NR15/Tier/MixAngle.lean#L68) がこれらの費用も同じ一試行の上界で抑える。

### 一桁の総額

[`Consumption.run`](../NR15/Root/ConsumptionPaced.lean#L30) が、親の交換を返す処理と上の子の処理をつなぐ。[`Consumption.tariff`](../NR15/Root/ConsumptionCost.lean#L20) は

$$
 N\left(Q_j(\mu,U,G)+U^{1/2+\mu}k_G\right)L(N)^\ell
$$

である。ここで $\ell$ は必要な対数の次数をまとめた定数である。[`Growth.Covers.estimate`](../NR15/Root/HxRates.lean#L364) は表の維持などの費用も加え、試行ごとの項と反転ごとの項に分ける。[`Trial.step`](../NR15/Root/HxResult.lean#L56) で一試行の状態更新と費用を結び、同じ価格での試行をまとめ、さらに全価格で合計すると $\sum_G k_G=K$ になる。$U=O(\rho)$ なので、§4 の評価を使うと

$$
 \sum_G Q_j(\mu,U,G)=O\bigl(\rho^{\beta_{j+1}+\mu}L(\rho)\bigr),\qquad
 U^{1/2+\mu}K=O\bigl(\rho^{3/2+\mu}L(\rho)\bigr).
$$

$\beta_{j+1}>3/2$ により両方が親の行指数に収まる。$U$ を $\rho$ に戻す定数倍と幅に依存する因子を外すと、[`Cost.High.total`](../NR15/Cost/Total.lean#L34) と [`Stage.total`](../NR15/Digit/Stage.lean#L115) が証明する合計は

$$
 \sum_G Q_j(\mu,\rho,G)+\rho^{1/2+\mu}K
 \le 135116\,\rho^{\beta_{j+1}+\mu}L(\rho)
$$

である。[`Control.Plan.total`](../NR15/Control/Price.lean#L86) が共通の因子を掛けて上位帯の価格を抑える。上位帯から中間帯、終盤までがつながると §2 の改善一回が完了する。

## 7　入力の寸法と重みに戻す

[`NR53.setup`](../NR53/Setup.lean#L22) は $h=\min(r,n)$ に行数を抑え、二つのコピーと補完対を使い、$2h$ 行、$2p+h$ 対の完全選択の問題に移す。[`NR53.priceCell`](../NR53/Setup.lean#L11) は、最大絶対値 $W_0$ に対し、元の対の各コピーに費用 $(h+1)(W_0-w_i)$、補完対に費用 $(h+1)W_0$ を付ける。完全選択は $h$ 対なので、最後の印による差を係数 $h+1$ で吸収できる。[`NR53.last_digit`](../NR53/Reduction.lean#L125) は両方のコピーで元の重み和が最大であることを示し、[`prepare_decode`](../NR53/Setup.lean#L60) が一つ目の答えを読む。

[`Digit.dimensions`](../NR15/Digit/Scale.lean#L43) と [`trial_bill`](../NR15/Digit/Scale.lean#L49) がこの増加を吸収する。[`Digit.Solver.correct`](../NR15/Digit/Solver.lean#L59) と [`setup_correct`](../NR53/Setup.lean#L70) が、元の行列で本数自由の最適な集合を得られることを示す。

[`Digit.prepare_count`](../NR15/Digit/Budget.lean#L52) が使う [`paid_high`](../NR53/Magnitude.lean#L47) は重み配列を走査して最大絶対値 $W_0$ を求める。最外の桁数は $L(h)+L(W_0)+3$ で、[`Phase.bound_count`](../NR53/Allowance.lean#L30) により $5L(n+r)L(W)$ 以下である。子の桁数は §5 の通りなので、$L(W)$ はこの一回だけ掛かる。

[`Digit.Solver.publish`](../NR15/Digit/Publish.lean#L108) は最外の読取り予算 [`Digit.reserve`](../NR15/Digit/Solver.lean#L16) に §1 の評価を適用する。[`charged_publication`](../NR15/Digit/Publish.lean#L44) は答えの各ビットに必要な読取り、追加料金、書込み、ループの費用をまとめる。[`publication_within`](../NR15/Digit/Publish.lean#L77) が出力までの時間を多重対数の次数に読取り予算の次数も加えた形で評価する。

最後に [`Digit.Published.goal`](../NR15/Digit/Goal.lean#L73) が元の列番号からの並べ替えと答えの書き出しを含める。旧版の費用式 `Within` を使う箇所の引数 $\varepsilon-1/6$ は、[`Digit.exponent_eq`](../NR15/Digit/Budget.lean#L13) の恒等式 $5/3+(\varepsilon-1/6)=3/2+\varepsilon$ によるものである。$\varepsilon>1/6$ という制限はない。零行または零列なら定数時間で空集合を返す。別ファイルの [`NR15.weighted_parity_execution`](../Execution15.lean#L20) で、実行時間の内訳と同じ実行の監査を確認できる。
