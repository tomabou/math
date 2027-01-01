# 数値制御の実行と操作列

`FastLDMI.ScalarMachine` から利用できます。名前空間は
`FastLDMI.Audit.ScalarMachine` です。

## どのプログラムに対する証明か

`Numeric.Machine.Prog f` は構文に数学的な仕様 `f` と静的な時間上界を付けています。
[Syntax](../FastLDMI/Audit/ScalarMachine/Syntax.lean) の `compile` は両方を取り除きます。
出力は入出力の型を持つ有限な `Instruction A B` です。任意関数を評価する命令、
比較器や費用を引数として受け取る命令はありません。仕様の書き換え
`Prog.cast` を挿入しても結果の命令が変わらないことを `compile_cast` で示します。

[Relation](../FastLDMI/Audit/ScalarMachine/Relation.lean) の `runs` は
この命令と入力から、戻り値と単位操作列の組を関係として定義します。
出力や操作列の等式は実行規則の結論です。実行時の検査に使うのは
先行命令が返した分岐値、タグ、添字などです。

[Correct](../FastLDMI/Audit/ScalarMachine/Correct.lean) の次の結果は
全プログラムと全入力が対象です。

* `prog_iff` は `runs (compile p) x r ↔ r = Steps.runProg p x` を示します。
  戻り値、操作の種類と順序を含む等式です。
* `prog_total` は有限の戻り値・操作列の存在と一意性を示します。
* `prog_exact` は戻り値が `f x`、操作列の長さが `p.time x` に等しく、
  さらに長さが `p.bound` 以下であることを同じ導出から示します。
* `call_iff` は `p.code.run x y t` を、戻り値が `y` で長さが `t` の
  操作列の存在と同値にします。

## 単位操作と記憶域

[Atom](../FastLDMI/Audit/ScalarMachine/Atom.lean) の `Primitive` は数値命令
29 種のうち等値判定を 4 種に分けます。比較するのは添字の数値、自然数、
真偽値、および 4 通りの規則番号です。数値リテラルは 0 以上 256 以下です。
データ構造は参照とし、対や木は要素への参照をそれぞれ 2 回、8 回格納します。
`test_fetch` はマスクの所属判定を表現しているビット列の 1 セルの読取りにします。

[Cursor](../FastLDMI/Audit/ScalarMachine/Cursor.lean) の `Up` と `Down` は
添字を一つずつ増減します。各反復の本体の操作に加えて、分岐、取得、格納、
添字更新を記録し、空の範囲でも最後の分岐を課金します。

[Memory](../FastLDMI/Audit/ScalarMachine/Memory.lean) の `put` は
一つの位置を上書きし、他の位置を変えません。`fill_iff` は
**予約した領域の元の内容を任意**にしても全セルと操作列が一致することを示します。
ゼロ初期化や既存配列の複製は必要ありません。
[Store](../FastLDMI/Audit/ScalarMachine/Store.lean) の `ArrayView` と
`MaskView` は同じ書込み結果を使います。`array_fetch` と `mask_fetch` により、
どちらも読取りは 1 セルです。証明に現れる他セルの不変性、全セルの初期化済み条件や
集合の外延性は、各読取りの前に走査する処理ではありません。

ここでは単位コストの添字付き記憶域と参照を仮定します。実メモリの割当方法や
Lean コンパイラが生成する機械語の時間については主張しません。

## 容量、べき乗、呼出し

[Template](../FastLDMI/Audit/ScalarMachine/Template.lean) の `Layout` は
全命令の種別、リテラル、分岐と部分命令の順序を保持します。型注釈を省き、
`Layout.plug` で配列・マスクの構築と昇降順ループの長さだけを置換できます。

[Control](../FastLDMI/Audit/ScalarMachine/Control.lean) の
`count_layout`、`zone_layout`、`unit_layout`、`move_layout`、
`ceilings_layout`、`selection_layout`、`normalization_layout` は、
各プログラムの命令列が固定のひな型から得られることを示します。
ひな型の 0 と 1 に代入するのは端点数の上限と木の容量です。
容量が一つのときはその容量のみを渡します。この比較は両方の分岐を含む静的な
命令列についてのものです。動的な実行でどちらを通るかは入力に応じて変わります。

[Parameters](../FastLDMI/Audit/ScalarMachine/Parameters.lean) の
`setup_layout` は固定定数 D, C に対して設定計算にも同じ性質を示します。
`power_events` と `literal_events` は実行される操作列を再帰的に与えます。
`power_charge` によると、底のプログラムに t 操作を要する d 乗の費用は
1 + d(t + 4) です。`literal_charge` によると加算で自然数 n を組み立てる
費用は 1 + 5n です。

[Bridge](../FastLDMI/Audit/ScalarMachine/Bridge.lean) では
`dispatch`、`runNum_iff`、`number_plan` が数値制御、リセット、呼出し記録に
接続します。`execute_replacement` は `Global.Spiral.execute` の
`Pulse.invoke` に渡る値と費用がこの実行から再構成できることを示します。
`formula_call` は設定中の固定多項式について、256 倍と桁の加算を含む
331 個の単位操作と呼出し 1 回を確認します。
`retry_guard` は再試行の零判定の 6 操作を確認します。
