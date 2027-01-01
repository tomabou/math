# 整数重みと双対価格を桁ごとに追う

[FastLDMI.PriceHistory](../FastLDMI/PriceHistory.lean) を読み込むと、以下の定理を `FastLDMI.Audit.History` 名前空間から利用できます。ここでは元の実行について、まず価格の移動幅による上界を示します。さらに [入力だけによる上界](MassBounds.md) を主定理に接続します。アルゴリズムに履歴の収集、価格のソート、上界の計算は追加しません。

## 結論と適用範囲

元の入力サイズを \(N=\texttt{inputSize}\)、最大絶対重みを \(W=\texttt{maxWeight}\) とします。桁処理中に呼び出した物理コマンドごとに、呼出し前後の森の価格の変化量を証明中で定義します。この変化量の全桁の合計を \(D\) とします。下で定義する \(D\) に対し、一般の歪対称入力から始まる実行について次を証明しています。

* 各コマンドの前後と、各桁の開始時・終了時に格納された森の**全座標の価格**に、共通の絶対値上界があります。端点の双対変数、料金、移動幅、引き継いだ辺長の総和にも同じ上界が使えます。
* この上界に必要な二進桁数は、\(N,W\) だけで決まる明示式と \(\texttt{bits}(D+1)\) の和以下です。下記の式に使う大きな冪は証明中の自然数です。プログラムがこれらの上界を値の詰め込みに利用する箇所はありません。
* \(D\) はただ一つの検証済みの実行履歴から決まります。\(D\) が小さいことは仮定していません。\(D\) の上界を \(N,W\) だけから導く定理はここには含みません。後続の [Mass](MassBounds.md) でこの変化量を抑えます。全ての作業領域の全ての瞬間のビット長やビット計算量は評価対象外です。

## どの実行を調べているか

1. [`skew`](../FastLDMI/Audit/History/Source.lean) は [`Global.Raw.correct`](../FastLDMI/Global/Raw/Transfer.lean) と同じ実装側の前提のもとで、`Reduction.Exec (runStorage …)` を元の整数入力から分解します。`k₀ ≤ 256` と [`dim_bound`](../FastLDMI/ReductionShape.lean) により内部寸法 \(n=\texttt{q.n}\) は \(d=256\cdot421N\) 以下です。準備された重み配列 \(c\) は分母 1 のスロットの値に一致し、\(|c_i|\le 1+\texttt{dim}\cdot W\) です。
2. [`stage_equiv`](../FastLDMI/Audit/History/Prepare.lean) と [`reserved_history`](../FastLDMI/Audit/History/Padding.lean) は二重の前後処理と、寸法の予約を含めた同値を与えます。戻り値と時計には両側の `Splice.duration` と `Signed.withOne` の 5、さらに予約の 22 と逐次実行の 1 が含まれます。配列の同一性は表現の対応を示す命題で、実行時に判定する条件ではありません。
3. [`native`](../FastLDMI/Audit/History/Native.lean) は `Driver.optimize (Raw.routines h q)` の出力・所要時間が与えられたとき、その実行と「同じ出力・時間について [`Recorded` と `Checked`](../FastLDMI/Audit/History/Run.lean) を満たす履歴がただ一つある」という命題との同値です。各桁が [`Page`](../FastLDMI/Audit/History/Page.lean) に対応します。[一意性](../FastLDMI/Audit/History/Canonical.lean) は初期化、各桁の実行、次桁の準備の決定性から従います。
4. [`unlabelled`](../FastLDMI/Audit/History/Projected.lean) で補助ラベルを消すと、各桁について `Raw.machine` 上で状態が連続した実際のコマンド列が得られます。依頼と時計の列は変わらず、\(D\) の計算にはラベルを除いた格納価格だけを使えます。履歴からの射影は `CallTree.Replay` によって示します。

## 一つの桁から次の桁に引き継ぐもの

既存の [FastLDMI.DualBounds](../FastLDMI/DualBounds.lean) では、桁の数値処理を [`replay`](../FastLDMI/Audit/Dual/Replay.lean) で再現します。[\(J=\texttt{quota}\ n=256\,\texttt{bits}(n)\)](../FastLDMI/ScalingDigits.lean)、[\(\texttt{base}\ J=2J+2\)](../FastLDMI/ScalingMark.lean)、\(F=4(2^{15}n^3(W+1)+\texttt{base}\ J+J)\) とおきます。[\(F\) の定義](../FastLDMI/Audit/History/Observed.lean) は直前の桁の価格を使いません。桁処理の開始時に端点価格の絶対値が \(P\) 以下、辺長の総和が \(L\) 以下なら、料金の絶対値は \(F\) 以下、端点価格の絶対値は \(2nF+2P+L\) 以下、移動幅は \(2nF+3P+L\) 以下です。[加算と探索の補題](../FastLDMI/Audit/History/Scalars.lean) には、実際の `Engine.results` の読出し、加算の前後、`Gliding.Ruler.scale` の値と費用も含まれます。探索の補題は入力重みに対する `Dual.DataBound` を使います。

引継ぎの際、直前の森で表に出ている通常の対の左右の価格を \(q_{iL},q_{iR}\)、料金を \(f_i\)、通常座標の負の価格の大きさの最大値を \(r=\max(0,\max_{i,s}(-q_{is}))\) とします。

* [対の和](../FastLDMI/Audit/History/Pairs.lean) は分岐で増えません。長さ \(a>0\) の分岐ごとに少なくとも一対の和が \(2a\) 減ります。[経路に沿って足す](../FastLDMI/Audit/History/Path.lean) と、最下層での各対の和が \(2f_i\) であることから、[読み出した森](../FastLDMI/Audit/History/Roof.lean) の \(L\) に対して
  \[
    2(L-1)\le\sum_i(2f_i-q_{iL}-q_{iR})
  \]
  が従います。[`recovered_read`](../FastLDMI/Audit/History/Read.lean) はこれが実際に `Harvest.Code.task` が返した森について成立することを示します。
* \(n\) は通常の対の個数以上です。\(U=n(F+r)\) とおくと、\(L\le1+U\)、引き継ぐ森の全価格の絶対値は \(2F+r+U\) 以下となります。したがって開始時の端点価格に使う上界は [\(P=2F+r+U+1+U\)](../FastLDMI/Audit/History/Limits.lean) です。初回の符号桁では直前の森を使わず \(r=0\) とします。物理的な森の全座標に対する初期化後の上界は [\(2(F+P)\)](../FastLDMI/Audit/History/Mount.lean) です。

## コマンドの変化量と全桁の上界

価格ベクトル \(q\) を両符号に複製して \(p_q=(q,-q)\) とします。価格が \(q\) から \(u\) に変わるコマンドに対し、ある置換 \(\pi\) が存在して全ての \(i\) で
\[
    p_u(\pi(i))\le p_q(i)+a
\]
となる最小の自然数 \(a\) が [`jump q u`](../FastLDMI/Audit/History/Profile.lean) です。両符号を使うので最大絶対値の増分は \(a\) 以下です。座標を並べ替えたり、符号を変えたりするだけなら 0 で済みます。`Nat.find` による最小化も置換も証明専用です。

[`variation`](../FastLDMI/Audit/History/Command.lean) はコマンド列上の和です。[変化がないと証明したコマンド](../FastLDMI/Audit/History/Dispatch.lean) は `reset`、`sizes`、`width`、`align` で、これらを除いて計算しても同じ値です。全桁にわたる和が [`displacement`](../FastLDMI/Audit/History/Progress.lean) です。ある桁の和が \(a\) のとき、次桁に渡す \(r'\) は \(2(F+P)+a\) 以下です。これを順に適用し、\(H=\texttt{horizon}\ n\ W\) とすれば、森の全座標の共通上界が
\[
    (4n+7)^{H+1}(F+1+D)
\]
となります。

## 共通のビット長

\(d=256\cdot421N\) と置き、\(F_d\) を \(F\) の式の \(n\) を \(d\) に変えた値、\(k=15+3\,\texttt{bits}(d)+\texttt{bits}(W+1)\) とします。\(\texttt{bits}(x)\) は \(\texttt{Nat.log2}(x)+1\) です。前節の森に加えて、桁ごとの料金、端点価格、移動幅、引き継いだ辺長総和を覆う一つの上界は
\[
    B=(16d+13)(4d+7)^k(F_d+1+D)
\]
です。[`Checked.uniform`](../FastLDMI/Audit/History/Envelope.lean) は全ページについて \(B\) を用いた `Box`、`Seen`、`Small` を与えます。[`digits`](../FastLDMI/Audit/History/Width.lean) は
\[
 B < 2^{\texttt{bits}(16d+13)+k\,\texttt{bits}(4d+7)+\texttt{bits}(F_d+1)+\texttt{bits}(D+1)}
\]
を示します。これは絶対値についての評価です。符号付き表現方式は固定しません。

Lean で全体の上界を取り出すには、`skew` の第一成分 `size` を内部寸法の上界として使い、第二成分の同値の順方向を与えられた `Exec` に適用します。そこで得られる履歴 `l` の証明を `ok : Checked q (maxWeight J) l`、ページの所属を `mem : j ∈ l` とすると、`ok.uniform bank.pos size mem` が上記の四つの評価です。`digits ((256*421)*inputSize n x y) (maxWeight J) (displacement l)` を適用すれば共通上界の桁数が得られます。

## 変化量の評価が及ぶ範囲

[局所的な変化量](../FastLDMI/Audit/History/Transport.lean) には、基底変換の前後に成り立つ条件を用います。`pivot` の変化量は 0、`trip` の変化量は移動時間以下、`repaired` の変化量は料金増分の総和以下です。[物理ハンドラの補題](../FastLDMI/Audit/History/Marked.lean) では `watch` を通常対の個数の 8 倍以下、`exchange` を選んだ対の個数の 8 倍以下に抑えます。これらの補題はそれぞれの前提を満たす処理に適用できます。

現行の `Global.Covered` は全ての複合コマンドをこれらの局所遷移に分解した証拠まで要求しません。例えば、[移動](../FastLDMI/Global/Travel.lean) と [キャッシュの引継ぎ](../FastLDMI/Global/Pack.lean) の入出力についての条件だけからは、内部で用いた全ての価格変換の履歴を取り出せません。このため \(D\) を消去するには、具体的な複合処理ごとに変化量を合成する追加の論証が必要です。[コマンド別の検査](../FastLDMI/Audit/Mass/Supply.lean) と [全履歴への適用](../FastLDMI/Audit/Mass/Transcript.lean) がこれを行います。単位コストの実行に対する本補題の利用に、語長制約や価格の大きさについての追加入力条件はありません。
