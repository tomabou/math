# 探索前の行列の絞り込み

[FastLDMI.TrimRows](../FastLDMI/TrimRows.lean) は [Fixed.materialize](../FastLDMI/Blocking/FixedFilter.lean) の各行を一度開き、取り出した行参照から1成分ずつ読む手順を与えます。以下の定理は `FastLDMI.Audit.TrimRows` にあります。

[Cells.trim](../FastLDMI/Blocking/FixedCells.lean) が呼ぶ `atMatrix` の1単位は、格納済みの行からの1成分の読み出しです。[row](../FastLDMI/Audit/TrimRows/Table.lean) は、行列と行番号の取得、行参照の読み出し、列走査への移動、完成した行の参照の保存を行います。この5操作が [AxisPivot.table](../FastLDMI/Blocking/AxisSetup.lean) の行ごとの `1+1+3` に対応します。出力表に行を登録する操作は外側の走査で別に数えます。

## セルと走査

[セルの手順](../FastLDMI/Audit/TrimRows/Cell.lean) は行列全体を受け取らず、既存行への参照、両添字とマスクを使います。添字レジスタは直和のタグと添字を保持します。

| 処理 | 操作数 |
|---|---:|
| 行添字のタグで分岐し、端点ならマスクを1回読む。ほかは真を返す | 2 |
| 列添字に対して同じ処理を行う | 2 |
| 両方のビットの論理積を取り、その値で分岐する | 2 |
| 真なら指定成分を1回読み、偽なら零を返す | 1 |

[Run.exact](../FastLDMI/Audit/TrimRows/Step.lean) は記録の各要素を `Steps.Event` の1操作に対応させます。`reads` と `cell_eq` は両分岐での実アクセスと `Cells.trim` との値・費用の一致を与えます。[scan_order](../FastLDMI/Audit/TrimRows/Scan.lean) と [order](../FastLDMI/Audit/TrimRows/Table.lean) は、格納順の行参照の取得、各セルのマスクと成分の読み出し、逆順の成分書込み、最後の逆順の行登録をすべて記録します。

[materialize_eq と materialize_cost](../FastLDMI/Audit/TrimRows/Table.lean) は元の `MM.Result` との等式と正確な操作数を証明します。軸全体の長さを $n$ とします。1回の走査に固定8操作と1要素ごとに本体以外の7操作が必要です。1行は $5+8+(7+7)n$ 操作、行列は $8+(20+14n)n$ 操作です。空表でも外側の8操作があります。

## 実際の呼出しと書込み費用

[dispatch_eq、search_eq](../FastLDMI/Audit/TrimRows/Search.lean) は `FixedFrames.dispatch` の絞り込み命令と `Fixed.search` に接続します。最短路探索は更新した表を受け取り、回答に従って後続の処理が決まります。[loop_eq](../FastLDMI/Audit/TrimRows/Loop.lean) は毎回この探索を呼ぶ反復の値・費用の一致です。

[maximum_eq と maximum_paid](../FastLDMI/Audit/TrimRows/Maximum.lean) は [Tier.Maximum.solve](../FastLDMI/Tier/Maximum/Solve.lean) に接続します。最初の入力は `Maximum.extract` が全成分を書いた表です。更新後は [Fixed.advanceState](../FastLDMI/Blocking/FixedLoop.lean) の中で [AxisPivot.run](../FastLDMI/Blocking/AxisPivot.lean) が書き戻した表です。

* [Filled.minimum と advance_filled](../FastLDMI/Audit/TrimRows/Source.lean) は入力表を作った処理の費用が、全行の書込み費用を含むことを示します。成分の計算費を除いても $8+(20+7n)n$ 操作以上です。
* [loop_paid](../FastLDMI/Audit/TrimRows/Paid.lean) は各探索に渡した表が、初期表と各更新結果を並べた列の先頭部分に一致することを示します。最後の更新で残りの探索回数が尽きれば、その表を次の探索に渡す必要はありません。
* `maximum_paid` の不等式では、初期表作成の全費用、実行した各更新の全費用、各探索の絞り込み費用を足しても、実際の `Maximum.solve` の費用以下です。入力と更新結果の列は検証用の観測で、プログラムの分岐には使いません。
