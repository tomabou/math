# 基本操作数と呼び出し費用の合計

[主定理](../FastLDMI/Main.lean) の [Gate.Guaranteed](../FastLDMI/Gate/Guaranteed.lean) に含まれる [ServiceSteps.Certified](../FastLDMI/ServiceFees/Certified.lean) と、その系 [unit_cost_D25W](../FastLDMI/Statement.lean) が対象です。入力を固定し、[Emits](../FastLDMI/ServiceFees/Flat.lean) が返す命令列を $w$ とします。$w$ には基本操作と、実引数を持つ名前付きの手続きが発行順に入っています。答えとこの列の組は一意です。

$$
\begin{aligned}
\sum_{v\in w} \mathrm{fee}(v)
 &= |\mathrm{primitives}(w)|+
    \sum_{k\in \mathrm{invocations}(w)}\mathrm{method}(k).\mathrm{cost} \\
 &\le C_\varepsilon N^{5/2+\varepsilon}\log(2+W)
\end{aligned}
$$

どちらの和もリストの各位置について取り、重複をそのまま数えます。プログラムと $C_\varepsilon$ を先に固定し、同じものをすべての体・零判定・寸法・入力について使います。

## 費用を決める箇所

1. [Language](../FastLDMI/ServiceFees/Language.lean) では、単位命令の種類と手続きの種類を別々に列挙します。[Decode](../FastLDMI/ServiceFees/Decode.lean) は両方の型を合わせたものと [Fine](../FastLDMI/ServiceSteps/Fine.lean) との全単射を与えます。各手続きを指定する情報は、手続きの種類と実引数です。
2. [runNamed](../FastLDMI/ServiceFees/Calls.lean) は手続きごとに結果の型、値、経過時間を一つの実行から得ます。型が寸法に依存するキャッシュ設定では、[planCost と rate_plan](../FastLDMI/ServiceFees/Calls.lean) で型の変換と時間の射影を分けます。
3. [separate](../FastLDMI/ServiceFees/Separate.lean) は命令数と費用を同時に分けます。基本操作と呼び出しの列を得るのは証明上の分類で、発行順はもとの命令列に残っています。定数を外から渡して手続きの時間を決める命令はありません。
4. [charges](../FastLDMI/ServiceFees/Flat.lean) がこの等式を主定理で選ばれた実際のプログラムに適用します。[Faithful](../FastLDMI/ServiceFees/Measured.lean) は最適性または不能性、各区間の費用、元の請求額と展開した費用の関係を同じ入力について保証します。

さらに、[手続きの実行関係](Gate.md) を使えば、探索では呼出しごとに子の有限実行から応答の値と費用が決まります。探索用の表を組み立てる `form` では [Traces.call_list](../FastLDMI/Gate/Traces/Main.lean) が各子の費用と呼び出すための31操作を、表の残りの作業と区別します。[answered_D25W](../FastLDMI/Statement.lean) は応答を発行順に並べた記録に直接この上界を与えます。

## 一つの命令も無料にならないこと

[原始操作と試行](../FastLDMI/ServiceFees/Actions.lean)、[印の更新](../FastLDMI/ServiceFees/Marked.lean)、[キャッシュと探索](../FastLDMI/ServiceFees/Entry.lean)、[ページ処理](../FastLDMI/ServiceFees/Procedures.lean)、[境界](../FastLDMI/Execution/Boundary/Lower.lean) の正の下界を組み合わせます。[fee_pos](../FastLDMI/ServiceFees/Selected.lean) は、プログラムと型が決まれば、実際に出現するかどうかによらず正の費用があることを示します。各引数での正の下界と、実際の手続き呼び出しで解の値を証明することとは別の主張です。[部分手続き](PartialCalls.md) の有限実行は個々の使用条件から示します。

[Decrease](../FastLDMI/ServiceFees/Decrease.lean) は任意の順序付き部分列 $v$ について

$$
\mathrm{bill}(v)+|w|\le\mathrm{bill}(w)+|v|
$$

を与えます。特に、$d$ 個の命令を取り除くと費用は少なくとも $d$ 減ります。[Cuts](../FastLDMI/ServiceFees/Cuts.lean) では、平坦な命令列と各区間の合計額からすべての区切りが一意に決まることを証明します。命令や配列全体の等値判定は実行に必要ありません。

## 補足の検査

* [検索の入口](Demand.md) と [検索の38操作](Query.md) は入出力・ジャンプ・呼び出しの料金を照合します。
* [未使用の行列領域](GaleRows.md) は任意の初期値を持つ領域から同じ結果と時間を得られることを示します。
* [正確な二等分](HalfAudit.md) は候補探索と幅計算で除算が必要な入力を限定します。[価格の偶奇](Parity.md) では二で割った整数商を単位操作としています。
* [実行の展開](ServiceSteps.md) は検索の各段階と命令列の関係を扱います。計時の対象は高水準の疑似コードです。Lean の評価器や証明の検査にかかる時間は含みません。
