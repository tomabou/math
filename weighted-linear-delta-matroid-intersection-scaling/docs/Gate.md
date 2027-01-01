# 探索の実引数、返り値と費用

[主定理](../FastLDMI/Main.lean) の [Gate.Guaranteed](../FastLDMI/Gate/Guaranteed.lean) は、入力から発行した命令列と各命令の応答を対応付けます。[answered_D25W](../FastLDMI/Statement.lean) は、出力と応答列の組の一意な存在と、各応答から得る費用の和の上界を与えます。

## 呼び出しが停止する根拠

[部分手続き](../FastLDMI/Pulse/Task.lean) の関係 `p x b t` は引数 $x$ で出力 $b$ を得る有限実行とその費用 $t$ を与えます。これを Lean の全域関数から扱うために `Pulse.call` は定義域外で使う既定値を持ちます。実際に発行された `routine` と `form` 内の子呼び出し が既定値に頼らずに実行できることを次の順序で示します。

1. [ready](../FastLDMI/Gate/Plate.lean) は子手続きの有限実行を要求する述語です。[View.verified](../FastLDMI/Gate/View/Verified.lean) は探索の不変条件から、この述語と探索用の表を作るための条件 `View.safe` の両方を導きます。この証拠を要求するように [root](../FastLDMI/Gate/Root.lean) を制限しても、手続きの保証は維持されます。実行時に停止性を判定する必要はありません。
2. [機器の組合せ](../FastLDMI/Gate/Equipment.lean) と [termination](../FastLDMI/Gate/Exists.lean) は、制限付きのプログラムにも停止する実行があることを示します。この補題の粗い指数は存在証明の中だけで使います。主定理の費用上界は [元の評価](../FastLDMI/ServiceFees/Transfer.lean) を使います。
3. [命令の包含](../FastLDMI/Gate/Command.lean) と [決定性による照合](../FastLDMI/Gate/Route/Public.lean) を使い、元の実行の各命令が同じ引数、応答と費用で制限付きの実行にも現れることを導きます。[batches](../FastLDMI/Gate/Restricted.lean) が実際の入力に適用します。
4. [各反復の実引数](../FastLDMI/Gate/Demand/Main.lean) は失敗して終わる回も含みます。[命令の合成](../FastLDMI/Gate/Console/Series.lean) と [制御列の復元](../FastLDMI/Gate/Roster.lean) でこれらを順に追います。[Paid.word](../FastLDMI/Gate/Paid/Word.lean) を使って [authentic](../FastLDMI/Gate/Receipt.lean) が各引数で子の有限実行の一意性、型付き応答と費用の一致を証明します。

## 探索用の表を組み立てる費用

[Paid.form_word](../FastLDMI/Gate/Paid/FormWord.lean) と [prepared](../FastLDMI/Gate/Receipt.lean) で、発行された各 `form` の引数で [Built](../FastLDMI/Gate/Views.lean) が成り立ちます。[Flow.send_paid](../FastLDMI/Gate/View/Flow.lean) は、子の応答を仮定したときに呼び出し全体を復元します。[issue_clock](../FastLDMI/Gate/View/Issue.lean) は、添字と保存値の読出し、局所参照、組の作成、接続、呼び出しにかかる費用を導きます。子の実行が $t$ なら、合わせて $31+t$ です。

[run_iff、trace と call_list](../FastLDMI/Gate/Traces/Main.lean) は実行と記録の両方向の対応、記録の一意性、子の列の一意性を証明します。$c$ 回の呼び出しが生じた場合、表を作る実行の費用は $H+31c+\sum_{j=1}^c t_j$ です。$H$ は [子以外の処理の記録](../FastLDMI/Gate/Traces/Costs.lean) から得ます。各 $t_j$ は実際の引数と返り値に対する `desk.process` の費用です。同じ引数を繰り返す場合も順序と重複を保存します。

## 費用の再構成

[reply](../FastLDMI/Gate/Reply.lean) の `form` 規則は上の記録を証拠として値と費用を返す `assembled` を、`routine` 規則は実際のタスクの実行を要求する `Returned` を使います。`routine` では子の費用を $t$ とすれば、呼出しを含む費用は $1+t$ です。上位の反復で既に数えた [準備の38操作](Query.md) は再加算しません。他の手続きは各 [実装](../FastLDMI/ServiceFees/Calls.lean) の返り値と時計を使います。[Replies](../FastLDMI/Gate/Replies.lean) は呼び出しと応答の順序付き対応で、重複を保存します。

[Run](../FastLDMI/Gate/Event.lean) の各命令には基本操作一つか、手続き名、実引数と型付き応答の組が対応します。[Finishes](../FastLDMI/Gate/Finish.lean) は元の入力から発行した命令であることを要求します。[Fact](../FastLDMI/Gate/Fact.lean) は次の等式と上界を証明します。

$$
T = \#\{\text{基本操作の出現}\} + \sum_{\text{各呼出し}}\text{応答の費用},
\quad T+\text{未使用分}=\text{元の記録の費用}
\le C_\varepsilon N^{5/2+\varepsilon}\log(2+W).
$$

全ての項が正なので、どの命令を消しても費用は減ります。`simultaneous` と `aligned` は、[保存値、スカラー記録、更新手続き、展開後の命令](PairExtension.md) が同じ位置で整合することを保証します。[小さい問題内の呼出し](Recursive.md) と [内部の部分手続き](Inner.md) にも個別の補助証明があります。

記録は証明で実行を観測したものです。分岐や応答を決めるときに記録を検索したり、配列全体を比較したりする必要はありません。[償却計算を含む時間の解釈](Metering.md) と [補助検査の範囲](GuardAudit.md) も参照してください。
