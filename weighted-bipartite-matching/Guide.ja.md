# 主定理からたどる証明とコスト付き疑似コード

このガイドの節参照と Lean コード内の旧節番号は、日本語の研究原稿『任意実重みの二部マッチング　強多項式時間の構成と証明』第4稿に対応します。[英語論文](paper/main.pdf)の節から証明を調べる場合は[論文と Lean の対応表](docs/proof-map.md)を使ってください。以下では、入力の頂点数の和を $n$、平行辺を含む入力辺数を $m$ とします。

[証明索引](ProofIndex.html) は単独の HTML ファイルです。展開後に新しいブラウザで開くと、主定理、プログラム、計算モデル、操作数、正当性と停止、符号長、隣接リストの各項目へ移動できます。宣言名とファイル名のほか、主要な宣言には「平行辺」「停止」などの日本語でも検索できる解説を付けました。ソース表示と解説はオフラインで使えます。「主定理からの参照経路をたどる」を開くと、選択した補題が主定理のどこに現れるかを確認できます。

## 1　読む順序

1. [統合主定理](BitBound/Main.lean) の `weighted_bipartite_matching_full` で結論を確認します。証明では存在量化されたプログラムに [`WM.program`](WeightedMatching/Main.lean) を代入します。
2. [入力と最適性](WeightedMatching/Problem.lean) の `Matching`、`Perfect`、`Cheapest` は、元の辺レコードのリスト上の条件です。出力には重みも番号も元のまま含まれます。[前処理との接続](WeightedMatching/Driver/Spec.lean) に `Solves` と `Cmd.observe` があります。
3. [基本命令](WeightedMatching/Code.lean) と [状態付き命令](WeightedMatching/RAM/Code.lean) で、どの操作をいくらで評価するかを確認します。時間の解析では常に `run` の `time` 射影を使います。
4. [`Driver.fast_spec`](WeightedMatching/Driver/Theorem.lean) は実行可能な単純グラフ上の辺削減を、元の多重グラフ上の二つの最適化問題に接続します。[独立性の証明](WeightedMatching/Independence/Driver.lean) は作業メモリの初期内容が結果にも時間にも影響しないことを示します。
5. [`Fast.fast`](WeightedMatching/Fast/Uniform.lean) の前提はプログラム生成時に固定する自然数 $J\ge91$ だけです。主定理では $J=96$ を使います。入力の重みやサイズに依存する仮定は残りません。
6. 高速分岐の中核は [`Engine.Ready.complete`](WeightedMatching/Engine/Loop.lean) です。前提となる動的データ構造は [`Chain.spec`](WeightedMatching/Chain/Design.lean) が再帰的に構築し、[数値検査](WeightedMatching/Gate/Tests.lean) が適用条件を保証します。

## 2　プログラムの入口

以下は Lean の式を読みやすくした表記です。`PerfectSolve` は [Driver/Perfect.lean](WeightedMatching/Driver/Perfect.lean)、`Both` は [Driver/Free.lean](WeightedMatching/Driver/Free.lean)、分岐は [Fast/Select.lean](WeightedMatching/Fast/Select.lean) に対応します。各呼び出しは同じ作業領域の更新後の状態を次へ渡します。

```text
Both(G)
    A ← PerfectSolve(G)
    元の辺番号から元のレコードを引く表を作る
    H ← 辺に現れる頂点を番号付けして鏡像グラフを作る
    B ← PerfectSolve(H)
    return (A, B の元グラフ部分を表から復元したもの)

PerfectSolve(G)
    E ← 各端点対について最小費用の1辺を残す
    M₀ ← 完全マッチング探索(G.l, G.r, E)
    if M₀ = none
        return none
    L ← 初期辺数と頂点数からサイズを計算する
    if Gate.test(96, L)
        S ← 動的な辺削減(G.l, G.r, E, M₀, L)
    else
        S ← 正確な増加路法で得たスラック零の辺
    return 完全マッチング探索(G.l, G.r, S)
```

- [平行辺整理](WeightedMatching/Parallel/Basic.lean) はアドレス $uG.r+v$ の1セルに1辺を保存します。端点の範囲から、同じアドレスになることと同じ端点対を持つことの同値を証明します。入力で使うセルに順に初期値を書き、逆順に費用を比較して同値なら先着を残します。計算量には [各走査](WeightedMatching/Parallel/Programs.lean) が含まれます。
- [無重み探索](WeightedMatching/HK/Driver.lean) は左右の個数が異なる場合や、左の個数が辺数を超える場合に早く返ります。残りではラベルの高さを制限した増加路探索を行い、残った不足を [Gap](WeightedMatching/HK/Gap.lean) で評価します。[探索全体の上界](WeightedMatching/HK/Theorem.lean) は $60000\,R(n,m)$ です。ここで $R(n,m)=1+m\lfloor\sqrt{\min(n,2m)}\rfloor$ です。
- [サイズ自由版](WeightedMatching/Mirror/Correct.lean) では、出現した頂点を [初出順に採番](WeightedMatching/Mirror/Number.lean) します。反対側に各頂点のコピーを置き、元の辺と鏡像辺の費用を重みの負、対応するコピーへの辺を零とします。最適な自由マッチングを両側に複製すると完全解が得られます。逆に完全解の両側は各々元のマッチングなので、最適完全解の元側は最大重みを達成します。変換後の頂点数は高々 $2n$、辺数は高々 $4m$ です。
- [辺削減の仕様](WeightedMatching/Reduction.lean) `Reduced G S` は、$S$ が元の辺リストの部分列であること、全ての最小費用完全解が残ること、残った辺だけの完全解は全て最小費用であることの三つです。この仕様は平行辺整理後のグラフで使います。平行辺のうち同値で落とした辺まで残すという主張はしません。

## 3　結果とコストを一緒に構成する方法

`Code W f` の添字 $f$ は数学的な意味です。`Op.eval` は命令の種類ごとに値を計算します。添字の関数を直接呼び出す箇所はありません。[Code.value](WeightedMatching/Semantics.lean) と [Cmd.value](WeightedMatching/RAM/Code.lean) が計算結果と添字の一致を帰納法で証明します。これにより、数学的な等式で表現を変更しても、操作数は同じ構文を評価したときのままです。

| 構文 | 評価と費用 |
|---|---|
| `atom a` | 値は `a.eval x`。費用は普通1、除算は零判定と後続操作で2です。分母が零のときは零を返します。 |
| `pair p q` | 両方の実行時間と、組を作る1操作を加えます。 |
| `seq p q` | $p$ の値を $q$ に渡します。純粋な式なら両方の時間に1を加えます。 |
| `branch t p q` | テストの実行時間と、選んだ側の実行時間と1を加えます。 |
| `runScan` | 空リストは1。1セルにつき本体の時間と6を加え、残りのリストへ進みます。 |
| `runLoop` | 残り回数が零なら2。1回につき本体の時間と6を加え、継続か終了を判定します。 |
| `Cmd.read`, `Cmd.write` | セルの読み書きは各1操作です。状態の受渡しや組の分解と構築を含む命令全体ではそれぞれ2、5です。 |

状態付きのループでは、さらに状態を受け渡す費用を加えます。[RAM/Amortized.lean](WeightedMatching/RAM/Amortized.lean) の残高は、実行時間を上から評価するための証明変数です。実行時の引数には現れません。

[自然数定数の生成と固定指数の冪](WeightedMatching/Repeat.lean) は加算や乗算を繰り返し、指数 $k$ の冪には $4k+1$ 操作を計上します。[整数平方根](WeightedMatching/Index.lean) も反復で実装し、入力 $d$ に対して $38d+11$ 以下を証明します。オラクルの評価式に現れる行列と有限集合は、[価格と方向を持ち上げる恒等式](WeightedMatching/Lift/Matrix.lean) などに使う証明上の対象です。実際の処理ではリスト、二分木、配列で要素や変更記録を順にたどります。

## 4　なぜ辺を削除できるか

§2 の核は [`Scale.matching_iteration`](WeightedMatching/Scale/Bipartite.lean) です。単純化した入力に完全解があれば、[増加路法の双対証明](WeightedMatching/Correct.lean) から全ての最小費用完全解に共通の最適価格が存在します。この存在証明を解析のために使います。高速分岐が開始時に最適価格を計算する必要はありません。

初期辺集合を $E_0$、生存辺集合を $E$、尺度を $s$、係数を $w$ とします。初期値は $E=E_0$、$s_e=w_e=1$ です。$M=2^L$、$K$ は検査済みの品質上界です。

```text
動的な辺削減
    グラフ、係数、報告用の森を初期化する
    最大 1 + 2^15 K^4 M (1 + 7L) 回繰り返す
        y ← 動的構造への問い合わせ
        Γ ≤ 0 なら生存辺だけを取り出して終了
        カットの利得としきい値を比較して一方の更新方向を選ぶ
        選んだ方向の加算を森に伝える
        報告された辺の尺度を読み出す
        尺度が M^4 を超えた報告辺を削除し、それ以外の報告辺の係数を更新する
        変更記録を子に伝え、次の問い合わせができる状態に戻す
```

[問い合わせの仕様](WeightedMatching/Scale/Basic.lean) では、$\Gamma$ は価格 $p$ の重み付き残差ノルムの上界です。$\Gamma=0$ なら正の係数により全生存辺で残差が零です。従って、生存辺上の完全解の費用はどれも同じ価格和に一致します。

$\Gamma>0$ の場合は $\delta=1/(16K^2)$、$\eta=\delta/64$ とします。[方向の選択](WeightedMatching/Root/Pulse.lean) は、利得が $\delta J_q$ 以上なら $-\eta B d/J_q$、そうでなければ $\eta(c-Bp)/\Gamma$ に対応する加算を選びます。ここで $J_q>0$ は問い合わせが返す方向ノルムの上界です。プログラム生成時の固定パラメータ $J$ と区別します。

[進捗の証明](WeightedMatching/Scale/Progress.lean) は、各最適解について [下側を接線で延長した対数](WeightedMatching/Scale/Log.lean) を使ったポテンシャルが1回につき少なくとも $\eta\delta/2$ 増えることを示します。[保護の補題](WeightedMatching/Scale/Barrier.lean) から最適解の辺は削除されません。[反復の不変条件](WeightedMatching/Scale/Iteration.lean) は、成功した更新の回数 $j$ について

$$
 j < 1+2^{15} K^4 M(1+7L)
$$

を与えます。従って、最後の反復を終えたのにまだ更新枝にいる場合は矛盾です。この推論が [外側ループの帰納法](WeightedMatching/Engine/Loop.lean) の残り回数零の場合に使われます。対数は証明の中にだけ現れます。

## 5　複合操作を基本命令に落とす箇所

以下のリンクは各段の代表的な証明または実装です。そこから各ファイルの `import` をたどると、より小さい手続きに到達します。

| 原稿 | Lean の入口 | 証明での役割 |
|---|---|---|
| §§3, 6 | [Protect](WeightedMatching/Protect/Programs.lean)、[Robust](WeightedMatching/Robust/Theorem.lean)、[Pricing](WeightedMatching/Pricing/Theorem.lean) | 価格の候補を作り、例外を管理します。入力の重みの桁を読む操作は使いません。 |
| §§7, 9.4 | [Expansion](WeightedMatching/Expansion/Median.lean)、[Circulation](WeightedMatching/Circulation/Time.lean)、[Pricing](WeightedMatching/Pricing/Proof.lean) | 中央値、補助グラフ、循環、縮約に必要な価格と時間を扱います。 |
| §§10, 11 | [Route](WeightedMatching/Route/Amortized.lean)、[Cut](WeightedMatching/Cut/Residual.lean)、[Game](WeightedMatching/Game/Theorem.lean)、[Repair](WeightedMatching/Repair/Finish.lean)、[Panel](WeightedMatching/Panel/Theorem.lean) | 増加路、疎カット、マッチングの重ね合わせ、削除後の補修を接続します。 |
| §§11, 12 | [Shard](WeightedMatching/Shard/Theorem.lean)、[Block](WeightedMatching/Block/Theorem.lean)、[Layer](WeightedMatching/Layer/Account.lean)、[Tower](WeightedMatching/Tower/Theorem.lean)、[Ruler](WeightedMatching/Ruler/Tree.lean) | 単位辺の手続きから係数付きの階層を作り、編集費用を償却します。 |
| §4 | [Lift](WeightedMatching/Lift/Price.lean)、[Oracle](WeightedMatching/Oracle/Lift.lean)、[Tree](WeightedMatching/Tree/Time.lean) | 子から価格と方向を持ち上げます。再帰の底でも探索と評価のプログラムを与えます。 |
| §§4, 8 | [Stage](WeightedMatching/Stage/Spec.lean)、[Epoch](WeightedMatching/Epoch/Update.lean)、[Roll](WeightedMatching/Roll/Theorem.lean)、[Chain](WeightedMatching/Chain/Design.lean) | 初期化、消去、辺の削除と挿入、利得変更、問い合わせの6操作を16段合成します。 |
| §5 | [Wire](WeightedMatching/Wire/Signal.lean)、[Forest](WeightedMatching/Forest/Family.lean)、[Batch](WeightedMatching/Batch/Trace.lean)、[Engine](WeightedMatching/Engine/Forward.lean) | 符号付きの和と絶対値の和を保ち、報告された辺だけを更新します。 |
| §§8, 13 | [Gate](WeightedMatching/Gate/Programs.lean)、[Fast](WeightedMatching/Fast/Assembly.lean)、[Driver](WeightedMatching/Driver/Theorem.lean) | 事前検査、更新全体、前後の探索、出力復元を同じプログラムの時間に含めます。 |

例えば [`Stage.Done`](WeightedMatching/Stage/Spec.lean) では、操作後の記録列が操作前の列の先頭に新しい列 $u$ を追加したものであることと、実際の時間 $t$、次に残す償却用の残高 $v$ について $t+|u|+v\le\mathrm{budget}$ を証明します。親で記録を適用する費用をこの $|u|$ から払えます。報告件数の累計 $r$ には別に [`Batch.Account.count`](WeightedMatching/Batch/Trace.lean) の $r\le |F|j$ が使われます。$F$ は固定した森の添字集合です。

## 6　一様な上界までの計算

単純化後の辺数を $m'$、頂点数を $n'$ とします。完全解の存在を確かめてから辺削減へ進むので $n'\le2m'$ です。[サイズの選択](WeightedMatching/Direct/Parameters.lean) と [`Fast.parameters`](WeightedMatching/Fast/Select.lean) から

$$
 m'+n'\le M=2^L\le196608(m'+1),\qquad 16\mid L,\quad L\ge16.
$$

原稿の微小な指数を、固定のパラメータを使う次の不等式に具体化しました。動的な再帰は16段で、補助グラフの構成には $D=16J=1536$ を使います。[補助量](WeightedMatching/Sizing/Parameters.lean) は $U=2^{5+\lfloor L/D\rfloor}$、[品質上界](WeightedMatching/Chain/Top.lean) は $K=U^{34}$、残りの深さ $r$ に応じた期間は $U^{Jr}$ です。`Chain.period_bounds` は原稿の期間との比が固定定数で抑えられることを示します。

1. [`Growth.Bound D k f`](WeightedMatching/Growth/Basic.lean) は $\exists a\;\forall L,\ f(L)\le (L+2)^a U^k$ を意味します。[費用の合成](WeightedMatching/Growth/Accounts.lean) と [`Fast.cost_bound`](WeightedMatching/Fast/Growth.lean) で、一連の実行に $k=18J+180$ を得ます。初期設定と事前検査も [`Fast.normal_bound`](WeightedMatching/Fast/Uniform.lean) に含まれます。
2. [`Growth.Bound.compare`](WeightedMatching/Growth/Absorb.lean) は $L$ の多項式因子を吸収します。$J=96$ では $4(18J+181)=7636\le7680=5D$ なので、十分大きい $L$ で費用上界の4乗は $M^5$ 以下です。最終評価に対数因子は残りません。
3. [`Gate.safe` と `Gate.eventual`](WeightedMatching/Gate/Tests.lean) が、検査通過時の前提と、十分大きい全サイズが通過することを保証します。検査失敗時には [`Tight.correct`](WeightedMatching/Tight/Optimal.lean) と [`Tight.P.reduce_time`](WeightedMatching/Tight/Programs.lean) の正確な増加路法を使います。その費用は $1200(m'+1)^3$ 以下です。
4. [`Fast.uniform`](WeightedMatching/Fast/Uniform.lean) は、残る有限個の $L$ の費用上界の4乗の和を定数に含めます。有限和を計算するのは証明上の定数を定めるためです。プログラムは未知の漸近的なしきい値を受け取りません。
5. [`Driver.fourth`](WeightedMatching/Driver/Rate.lean) は単純性から $m'\le (n')^2$ を使い、$T^4\le B^4(m'+1)^5$ を $T\le4B R(n',m')$ に変換します。最後に [`Driver.mirror_rate`](WeightedMatching/Driver/Theorem.lean) の $R(2n,4m)\le16 R(n,m)$ と前後処理の費用を合わせ、[主定理の上界](WeightedMatching/Main.lean) を得ます。

### 隣接リスト入力の系

[`WM.Adjacency.adjacency_lists`](WeightedMatching/Adjacency.lean) では、左右の各頂点に1行を与え、孤立点の行は空にします。各辺レコードに両端点が入っており、左側を順に連結した列が元の辺リストで、右側を連結した列はその並べ替えです。プログラムは両側を全て走査し、左側の順序で辺リスト版に渡します。1側の行数を $d$、その総辺数を $s$ とすると、[各行の長さを合計する費用評価](WeightedMatching/FlatPay.lean) により連結は $53d+38s+7$ 以下です。両側と行数の計算を合わせた `read.time` は $68n+76m+40$ 以下となり、同じ正しさと $O(1+n+m\sqrt n)$ の上界が従います。

## 7　原稿から変更した実装上の選択

単位コストの四則演算と添字演算を使い、§13.4 の結論に必要な範囲で手続きを具体化しました。原稿の全中間補題を逐語的に移したものではありません。

- §§1.3, 9.1 の前処理には、出現したキーのセルだけを初期化する配列と高さ制限付きの増加路探索を使います。隣接リスト入力については第6節の系で読取り費用を追加します。
- §§5.2–5.4 の加算では正確な体の商を使い、選んだ方向に対する伝達誤差が零であることを [`Root.Transfers.pulse`](WeightedMatching/Root/Pulse.lean) で証明します。報告された辺の係数は [二分探索](WeightedMatching/Round/Grid.lean) で $M^{-30}$ 刻みに切り下げます。[係数の誤差](WeightedMatching/Round/Coefficient.lean) と [更新の正当性](WeightedMatching/Round/Increment.lean) を別々に示します。
- 森の管理には固定深さの配線、永続的な二分木、[キーのビットを順にたどる辞書](WeightedMatching/Trie/Programs.lean) を使います。[報告処理](WeightedMatching/Forest/Collect.lean) では抽出した要素を一時的な根から順に外し、更新量の読出し用に元の根を残します。全体のコピーは行いません。
- §§8.1, 8.3 のパラメータを固定し、事前検査の時間と両分岐の時間を直接評価することで、§1.2 の命令ごとの外部タイマーを省きました。高速分岐に入った後の正当性と停止には、上記の `Reduced` と `Ready.loop` の証明を使います。§2.5 の系や §9.3 の独立した参照用解法は主定理の前提に用いません。
- 主定理では実数の厳密な乗除も単位コストの対象です。実重みに許す演算を加減算と比較だけに制限した場合まで、この証明の適用範囲を広げてはいません。

## 8　有理入力の符号長

[入力の符号長](BitBound/Input.lean) $B$ は左右の頂点数と、各辺の番号、両端点、重みの分子の絶対値と分母の二進桁数、および各辺の符号1ビットの合計です。零にも1桁を数えます。このため $m\le B$ です。入力の分母の積は $2^B$ 以下です。

[数値の記録](BitBound/Trace.lean) は各分岐の条件と次の入力を `run` から読み取ります。算術操作の両引数と結果、比較の引数、数値定数、配列のアドレス、回数制限のカウンタが対象です。参照の移動やセルの分解は新しい数値を生成しません。[記録長の証明](BitBound/Traffic.lean) は、全ての構文について記録数が対応する操作数の3倍以下であることを示します。この記録は解析のためのもので、マッチングプログラムに記録列を作る処理は含まれません。

[共通分母の証明](BitBound/Window.lean) は、各値に段階 $i\le8$ を割り当て、補助時刻 $t$ での絶対値と共通分母をそれぞれ $2^{(2(t+1))^{i+1}}$ 以下に保ちます。大きい段階の分母は小さい段階の分母の倍数です。[演算ごとの証明](BitBound/Arithmetic.lean) では、加減算には同じ段階を使えます。乗算では少なくとも片方、除算では分母に当たる値を、結果より低い段階に置きます。ここで生じる分母の増加を、段階間の上界の差で吸収します。これにより、同じ値を際限なく二乗するようなプログラムにはこの証明を適用できません。

[自動生成する証明](BitBound/Certified.lean) は実際の `WM.program` を入力にして、各構文に対応する安全性補題を適用します。手続きに共通の入出力条件と反復不変条件を探索し、再帰的に定義した手続き族は自然数の帰納法で証明します。探索の正確さは仮定しません。生成器が誤った段階を選べば、大小関係の証明や部分手続きの型が一致せず、カーネルで受理されません。

補助時刻の増加は操作数以下で、$R(n,m)\le1+2m^2$ です。[最終的な式](BitBound/Main.lean) は

$$
 P_C(B)=2\bigl(2(B+C(1+2B^2)+1)\bigr)^9.
$$

記録された各値 $x$ について、整数 $a$ と正の自然数 $d$ が存在して $xd=a$、$|a|,d\le2^{P_C(B)}$ となります。各々の絶対値を $P_C(B)+1$ 桁以内で表せるので、分子の符号を含めても符号長は多項式です。最初から作業領域に任意の巨大な数を書き込んだ場合の格納長は対象に含めず、符号長の節では [`blank`](BitBound/Input.lean) を使います。解と時間の一意性は全ての初期作業領域について成立します。

## 9　検査結果の解釈

[Audit.lean](Audit.lean) の `#print axioms` と [独立した再検査](Tools/Replay.lean) は検査の役割が異なります。前者は定理が利用する公理を列挙します。後者は Lean と mathlib 等の外部依存にプロジェクト自身の宣言が含まれていないことを確認し、定義、定理、帰納型を Lean カーネルに再提出して型と値を照合します。型の生成に用いたメタプログラムを主定理が論理的に参照していないことも検査します。

[分岐条件の検査](Tests/Checks.lean) では、完全解のある内部入力の辺数が $2^{7600}$ 以下なら $L<7680=5D$ なので、検査により小規模分岐が選ばれることを証明しています。この大きな境界は十分条件です。逆に、ある辺数以上の全ての実行可能な内部入力で動的な分岐に入ることも証明します。`Checks.unbounded` は任意の自然数 $n_0$ に対して、大規模分岐の判定を通る辺数 $n_0$ 以上の単純グラフを構成します。左右に同数の頂点を置き、各頂点 $i$ を反対側の $i$ に結んだ重み零の辺だけを使うため、全辺が完全マッチングです。この存在は Lean で証明し、数値テストの対象は小規模分岐としています。

`Checks.agreement` は、元の入力で $4m\le2^{7600}$ なら、実数上での特化版と主定理のプログラムの実行が、返す解、最終作業領域、操作数まで一致することを示します。4倍は鏡像グラフの辺数を含めるためです。特化版にはサイズ計算と実際に通る事前検査の命令を残し、到達しない大規模分岐を省いてあります。

実行テストでは同じ特化版の重み型を有理数にします。778入力は、個別の10例、2×2の各端点対を辺なし・負・零・正の4通りにした256例、3×3の辺の有無を変えた512例です。入力例の真値は、別の手続きで全ての辺部分集合を調べて計算します。一般の実数入力での保証は第1節の主定理が与えます。

[有理数での実行例](Tests/Checks.lean) の一つは次の入力です。

| 辺番号 | 左端点 | 右端点 | 重み |
|---|---|---|---|
| 0 | 0 | 0 | 5 |
| 1 | 1 | 1 | −1/2 |
| 2 | 0 | 1 | 3 |
| 3 | 1 | 0 | 1/2 |

左右2頂点で、最小費用完全解は辺2と3の合計 $7/2$、サイズ自由の最大重み解は辺0だけの $5$ です。[実行ログ](verification/checks.txt) で、この両方を返すまでの操作数は75,204です。検算用の全列挙はマッチングプログラムの外で実行します。この例のように二つの解の辺数は異なることがあります。テストでは最適解が複数なら値と許容性で合否を決め、同じ入力で作業メモリを変えたときは出力リストの順序と操作数も照合します。
