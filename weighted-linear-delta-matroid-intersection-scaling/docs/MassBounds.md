# 入力だけで決まる森の価格のビット長

[公開主定理](../FastLDMI/Main.lean) の実行記録 $r$ について、[Mass.input_bound](../FastLDMI/MassBounds.lean) が価格に関する結論を取り出します。以下で補題名の接頭辞 `Mass` は `FastLDMI.Audit.Mass` を指します。

## 結論

共有部分の大きさを $n$、二つの非共有部分の大きさを $x,y$ とし、$N=n+x+y+1$、$W=$ `maxWeight J` とします。主定理で固定した $\varepsilon>0,C>0$ に対して

\[
\begin{aligned}
 L(u)&=1+\lfloor\log_2 u\rfloor\quad(u\ge1),\\
 T&=\left\lceil C N^{5/2+\varepsilon}\log(2+W)\right\rceil,\\
 H&=3T+32(33+L(N))(33+L(N)+L(W+1)).
\end{aligned}
\]

[Mass.allowance と Mass.bitCount](../FastLDMI/Audit/Mass/Public.lean) が $T,H$ を定義します。整数の絶対値は **$2^H-1$ 以下** です。符号を別に表すなら絶対値用に $H$ ビットを用意できます。$W=0$ と共有・非共有部分が空の入力でも $N,W+1$ はともに正です。

[Mass.fixed](../FastLDMI/Audit/Mass/Fixed.lean) は公開記録の呼び出し列 `r.calls` を、実際に選ばれた実装に関する型の等式で読み替えます。[Mass.events](../FastLDMI/Audit/Mass/Transcript.lean) がその列の次の値を一つの上界で押さえます。

- 外側の二進スケーリング各桁の開始・終了時に森が保持する全価格。
- 数値処理の各コマンドの入力・出力に現れる森の全価格。終端座標と各対の二つの座標を含みます。
- `prepare` の引数、`width` の各座標の指定済み上限と応答、`raise` の全入力幅、各終端の増分と加算前後の双対変数。[Price.Verified](../FastLDMI/Audit/Price/Bounds.lean) が増分の計算と加算式も保持します。

この評価は公開実行中の外側の森と上記の引数・応答を対象とします。データ構造内部で各命令が一時的に作る全整数や再帰的に呼ぶ全問題の全価格に同じ式を主張するものではありません。$H$ は上界を証明するための数で、アルゴリズムが $2^H$ を生成する手順はありません。ビット長の制限やビット操作の単位費用も仮定しません。

## コマンドごとの証明

全価格座標を集めた配列 $q$ に対して、証明の中で $M(q)=\sum_i |q_i|$ を考えます。[Mass.Basic](../FastLDMI/Audit/Mass/Basic.lean) の `mass` です。価格を入れ替えたり符号を反転したりするだけなら $M$ は保存されます。

公開入力から構成した物理問題の寸法を $m_0$ とします。これは二進スケーリングを実行する機械の `p.n` で、$m_0\le d=256\cdot421\,N$ です。一つの桁で料金の絶対値と移動幅が $b$ 以下であるとき、[Mass.step](../FastLDMI/Audit/Mass/Step.lean) は入力 $q$ と出力 $q'$ に対して

\[
 M(q')\le 2M(q)+32(m_0+1)^3(b+8)
\]

を示します。次の個別評価を [一つの上界](../FastLDMI/Audit/Mass/Term.lean) にまとめました。

| 実際の命令 | 評価の根拠 |
|---|---|
| 上側の観測と一括処理 | [MassHigh](../FastLDMI/Audit/MassHigh/Main.lean) と [High](../FastLDMI/Audit/Mass/High.lean) が各増加を $32m_0^3$ 以下と評価します。 |
| 最大化、解放 | [Lower](../FastLDMI/Audit/Mass/Lower.lean) が絶対値の総和の保存を証明します。 |
| 下側の消費、準備 | [Process](../FastLDMI/Audit/Mass/Process.lean) と [MassTier](../FastLDMI/Audit/MassTier/Main.lean) が、価格改訂のある場合も $M(q')\le 2M(q)+10\,\lvert I\rvert (b+4)$ を示します。$I$ は対の添字集合です。 |
| 共通移動、個別移動 | [Travel](../FastLDMI/Audit/Mass/Travel.lean) と [Uplift](../FastLDMI/Audit/Mass/Uplift.lean) が各移動の価格変化を追います。[Convoy](../FastLDMI/Audit/Mass/Convoy.lean) は個別更新の列に沿って、先行する別領域の更新で変化しなかった価格を引き継ぎます。 |
| その他 | [History.unchanged](../FastLDMI/Audit/History/Dispatch.lean) が価格配列の一致を示します。 |

### 価格改訂での要点

[Filter](../FastLDMI/Audit/Mass/Filter.lean) では、改訂の行列に対する非零成分上の価格順序に、単調関数 $x\mapsto x-|x|$ を適用します。行列が可逆なので行列式に非零な置換項があります。その項に沿って足すと

\[
 M(q')-\sum_i q'_i \le M(q)-\sum_i q_i
\]

が得られます。値の変わらない終端座標を消去し、対の両座標の**符号付き和**を [Mass.charges](../FastLDMI/Audit/Mass/Cache.lean) で抑えます。[Fold](../FastLDMI/Audit/Mass/Fold.lean) は封印された下位成分も帰納的に含めます。観測の有無による一座標の料金差は [Effect](../FastLDMI/Audit/Mass/Effect.lean) によって高々 $4$ です。

## 各桁から入力だけの上界へ

[PriceWitness](PriceWitness.md) における $D$ は、同じ実行記録の各遷移に対する価格変位の総和です。一つの遷移の変位は $M(q)+M(q')$ 以下です。[Variation](../FastLDMI/Audit/Mass/Variation.lean) がこの事実と一回ごとの評価を合成します。固定した桁で、加算項を $A=32(m_0+1)^3(b+8)$、コマンド数を $k$ とおくと

\[
 M(q_{\mathrm{end}})+D_{\mathrm{digit}}+A
 \le 8^k(M(q_{\mathrm{start}})+A).
\]

次の桁で用いる価格の初期化には、前の桁の終了時の実際の負の価格が関わります。[Extent](../FastLDMI/Audit/Mass/Extent.lean) はその量を $M(q_{\mathrm{end}})$ 以下と評価し、[Chain](../FastLDMI/Audit/Mass/Chain.lean) が初回から最後の桁までを結びます。桁数の上界を $K_0=15+3L(d)+L(W+1)$、[Expansion](../FastLDMI/Audit/Mass/Expansion.lean) の係数を $P(d)=d(4d+7)+32(d+1)^3(16d+21)+1$、[料金の上界](../FastLDMI/Audit/History/Observed.lean) を $F(d,W)$ とおくと

\[
 D+1 \le 8^T P(d)^{K_0}(F(d,W)+1).
\]

ここで時間 $T$ を代入できるのは [Mass.clock](../FastLDMI/Audit/Mass/Clock.lean) が、各コマンドの実際の呼び出しには少なくとも一単位の支払いがあり、その個数が公開実行の時間以下であることを証明するためです。[Domain](../FastLDMI/Audit/Mass/Domain.lean) と [Deliver](../FastLDMI/Audit/Mass/Deliver.lean) が計算に必要な前提を各コマンドに対応付けます。検証用の前提を実行時に判定する手順はありません。

[Bits](../FastLDMI/Audit/Mass/Bits.lean) がこの不等式を [PriceHistory](PriceHistory.md) の価格評価と合成し、[Factors](../FastLDMI/Audit/Mass/Factors.lean) と [Size](../FastLDMI/Audit/Mass/Size.lean) が対数を評価します。[Mass.fixed_of_evaluates](../FastLDMI/Audit/Mass/Fixed.lean) に残る時間条件は $r.\mathrm{cost}\le T$ だけです。公開主定理では同じ実行に対する所定の時間上界からこの条件を証明します。
