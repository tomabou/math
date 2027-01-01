# 上位操作の局所プログラム

[主定理](../FastLDMI/Main.lean) の `Wires.Driven` は、実行した上位の各操作に対して、発行した命令の区間を与えます。ここでは局所計算の返り値と区間を同時に定める部分を説明します。

## 使用できる命令

[Plan](../FastLDMI/Execution/Locals/Plan.lean) の型 `Plan m i K Γ A` は、現在の入力の型が `Γ`、結果の型が `A` である有限の構文です。コストを数で指定する命令や、任意の Lean 関数を評価する命令はありません。

- [Source](../FastLDMI/Execution/Locals/Source.lean) は入力、束縛した結果、現在の添字など、すでに手元にある値を選びます。レコードの[射影](../FastLDMI/Execution/Locals/Fields.lean) の種類は固定されています。表を指す値の受け渡しでは内容は複製しません。
- [Read](../FastLDMI/Execution/Locals/Read.lean) は引数の取り出し、整数演算、表の一要素や所属ビットの読み取りなどを実装します。[Seal](../FastLDMI/Execution/Locals/Seal.lean) はプログラムで使うレコードを組み立てます。
- [Invoke](../FastLDMI/Execution/Locals/Invoke.lean) は下位の手続きと実引数を決めます。たとえば `pivot` は対象行列と添字集合を渡します。費用はその引数に対する[下位の計算](Tables.md) から取ります。
- `bind` は前の命令の結果を一度保存し、次の処理の入力に加えます。`choose` と `view` は判定して選んだ側だけを実行します。

## 表と集合

[Plan.Exec](../FastLDMI/Execution/Locals/Exec.lean) は入力、返り値、発行した命令列の関係です。表の構築と集合の選択には [Traverse](../FastLDMI/Execution/Locals/Traversal.lean) を使い、毎回一つの添字で同じ本体を実行します。各回の記録にはその本体の命令とセルへの書き込みなどが含まれます。

[Write](../FastLDMI/Execution/Locals/Write.lean) では、書き始める前のセルの内容は任意です。走査し終えたとき、[written_table と written_mask](../FastLDMI/Execution/Locals/Completed.lean) により、すべてのセルが求める値を持ち、発行した命令列も対応する表計算と一致します。この等式により、Lean の関数や有限集合を使った表現に、個別に構築する費用を結び付けます。

## 実際に使うプログラムと主定理の関係

[Stored](../FastLDMI/Execution/Locals/Stored.lean) の26通りの規則が各局所処理にコードと入力を割り当てます。たとえば [初期化](../FastLDMI/Execution/Locals/Boot.lean)、[要求の準備](../FastLDMI/Execution/Locals/Requests.lean)、[ピボット](../FastLDMI/Execution/Locals/Pivot.lean) です。

1. [Plan.terminates](../FastLDMI/Execution/Locals/Exact.lean) は固定したプログラムと入力に対し、返り値と有限の命令列の組が一意に存在することを示します。
2. [Stored.expand](../FastLDMI/Execution/Locals/Expand.lean) と [installed](../FastLDMI/Execution/Locals/Installed.lean) が従来の展開規則との往復を与えます。[follows と iff_expand](../FastLDMI/Execution/Locals/Transfer.lean) は同じ実行から返り値、命令列、費用を復元します。
3. [Frame](../FastLDMI/Execution/Locals/Frame.lean) は上位の基本操作、局所計算、手続き呼び出しを受け取ります。手続きの内部には [Wires](Wires.md) の実行規則を使います。[Aligned](../FastLDMI/Execution/Wires/Align.lean) が全区間を実行順に結びます。
4. 上位操作の列と最終的な命令列を固定すると、この分割は [Aligned.unique](../FastLDMI/Execution/Wires/Unique.lean) により一意です。各命令の費用が正なので、同じ位置から始めて同じ費用を使い切る二つの区間は同じ位置で終わります。上位操作の列に沿ってこれを繰り返します。
