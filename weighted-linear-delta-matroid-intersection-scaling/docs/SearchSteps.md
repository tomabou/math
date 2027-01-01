# 探索と配列の測定

[SearchSteps.lean](../FastLDMI/SearchSteps.lean) では探索手続きの記述から基本操作列を生成し、呼び出し元の費用と照合します。表中の定数はこの疑似コードの上界です。

| 対象 | 実行が保証すること | 参照 |
|---|---|---|
| 探索と局所更新の言語 | 出力の一致、操作列の長さと時間の一致、長さがコードの上界以下であること | [scan_iff](../FastLDMI/Execution/Steps/Scan.lean)、[micro_iff](../FastLDMI/Execution/Steps/Micro.lean) |
| 森の更新 | 行列の条件と活動状態の不変条件の下で更新の仕様を満たし、操作数は $192000(\lvert V\rvert+1)^2$ 以下 | [forest_step](../FastLDMI/Execution/Steps/Dispatch.lean) |
| 接触探索 | 終状態の閉包条件とその状態から決まるラベル、操作数は $52000(d+1)(r+1)$ 以下 | [search_exact と search_spec](../FastLDMI/Execution/Steps/Search.lean) |
| 接触探索の呼び出し側 | 前後の変換を含め値と時計が一致し、操作数は $54000(d+1)(r+1)$ 以下 | [displayTraced_eq と displayTraced_ok](../FastLDMI/Execution/Steps/Gale.lean) |

ここで $d$ は配列の添字数、$r$ は右側の候補列の長さです。各局所定理では入力の整合条件も明示しています。全体の定理で入力に課す行列条件は歪対称性です。

## 実行する枝と費用

[Evaluation](../FastLDMI/Execution/Steps/Events.lean) は返り値と、読み書き、判定、算術、分岐などを一項ずつ持つリストからなります。`compose` は一つ目の計算結果を二つ目に渡し、操作列の間に一回の制御移動を記録します。`cond` は条件を実行して選ばれた枝だけを実行します。実行の記録は証明で観測するデータであり、探索がリストを組み立てたり読み返したりする必要はありません。

[Scan](../FastLDMI/Execution/Steps/Scan.lean) と [Micro](../FastLDMI/Execution/Steps/Micro.lean) のコードには、意味を表す関数 $f$ と費用上界 $n$ が型の添字として現れます。インタプリタはコードの構成子を再帰的にたどります。上界を大きくする `cap` を通っても操作列は変わりません。[Walk](../FastLDMI/Execution/Steps/Walk.lean) と [Array](../FastLDMI/Execution/Steps/Array.lean) がループの判定、添字の更新、セルへの書き込みを数えます。

## 配列を更新しながら走査する場合

[Live](../FastLDMI/Execution/Steps/Live.lean)、[Duration](../FastLDMI/Execution/Steps/Duration.lean)、[Visit](../FastLDMI/Execution/Steps/Visit.lean) が、探索中の二つの表をその場で更新できることを示します。走査するキー列には重複がなく、未訪問のキーの二つのセルは変更されていません。加えて、親として読むセルについては既に印があるという不変条件が使えます。このため、更新済みの配列でも次の処理の分岐と費用が保存されます。

[Selection](../FastLDMI/Execution/Steps/Selection.lean)、[Pass](../FastLDMI/Execution/Steps/Pass.lean)、[Repeat](../FastLDMI/Execution/Steps/Repeat.lean) が選択、走査、繰り返しを組み立てます。[Search](../FastLDMI/Execution/Steps/Search.lean) で繰り返し回数を決めるカウンタもリストの一項ごとの操作列を持ちます。

