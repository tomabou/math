# 発行命令を一意に定める

[主定理](../FastLDMI/Main.lean) の `Console.Detailed` では、要求の種類から実行するコードを固定しています。得られる命令列には手続き名と実引数が記録されます。[Console.Native](../FastLDMI/Execution/Console/Native.lean) の最初の結論は、**出力とこの命令列の組が一意に存在する**という主張です。これは、与えられた命令列の区間だけを一意に定める [Wires.Aligned.unique](../FastLDMI/Execution/Wires/Unique.lean) と組み合わせて使えます。

## 命令の構文と実行規則

[Routine](../FastLDMI/Execution/Console/Routine.lean) は実行前の環境 `Γ` と出力の型 `A` を持つ有限の構文です。各要求の実装を [body](../FastLDMI/Execution/Console/Program.lean) で指定しています。ルーチンを選ぶのは要求のタグで、行列、重み、双対変数、集合などは既存の値や配列の参照として渡します。

|構文|意味|
|---|---|
|`compute`|[入力の取り出し](../FastLDMI/Execution/Console/Input.lean) と[局所プログラム](Locals.md) を実行します。|
|`service`|実引数を作り、[Gate](../FastLDMI/Execution/Console/Gate.lean) の指定する処理を呼び出します。[Dispatch](../FastLDMI/Execution/Console/Dispatch.lean) は、その処理に対する [Device](Wires.md) の返り値と発行した命令を使います。|
|`arithmetic`|有効な添字の個数を数える処理か、区間を決める処理を[数値命令](ScalarMachine.md)で実行します。|
|`bind`|最初の結果を保存し、環境に追加して次の部分木を実行します。|
|`choose`|条件を読み、分岐し、選んだ側だけを実行します。|
|`decode`|タグを調べ、内容のある場合に環境へ追加して続行します。内容のない場合に値を返す規則はありません。|

[Arg](../FastLDMI/Execution/Console/Arguments.lean) で利用できる値の参照や射影も列挙しています。`output` と `clear` は直後の `put` に渡す各フィールドの供給元を指定します。その [commit](../FastLDMI/Execution/Locals/Page.lean) で各読み出しを数えます。[Routine.single](../FastLDMI/Execution/Console/Determinism.lean) の証明は、固定したプログラムのどの規則でも、入力が同じなら成功する導出の返り値と命令列が一致することを示します。

## 実際のコード

|要求|処理|
|---|---|
|[初期化・森の取得・読出し](../FastLDMI/Execution/Console/Storage.lean)|三つの格納処理を現在の入力で実行します。|
|[reset](../FastLDMI/Execution/Console/Reset.lean)|添字数と区間を計算し、上位の再構成が必要な場合だけ `rebuild` に進みます。|
|[watch・batch](../FastLDMI/Execution/Console/Band.lean)|現在の重みを引数にし、得た報告を渡します。|
|[maximum・consume・prepare](../FastLDMI/Execution/Console/Panel.lean)|処理の結果を新しいメモリとして保存します。|
|[release・align](../FastLDMI/Execution/Console/Release.lean)|区間の情報に従って解放するか、現在のページを渡します。|
|[sizes・width](../FastLDMI/Execution/Console/Width.lean)|大きさを求めるか、提案された幅を調べ、結果を保存します。|
|[raise](../FastLDMI/Execution/Console/Raise.lean)|単独での移動、上位での処理、下位での処理から選び、それぞれの返り値を使います。|

[Represents](../FastLDMI/Execution/Console/Represents.lean) は、物理操作からルーチンの実行を得る方向と、ルーチンから元の物理操作の実行を得る方向の両方を要求します。いずれの方向でも出力は同じで、上位操作に対応した命令区間が得られます。[Command](../FastLDMI/Execution/Console/Command.lean) で、任意の要求、ページおよび木に対してこれを示しています。

## 全体の実行

[Setup](../FastLDMI/Execution/Console/Setup.lean) は、寸法の計算結果を次の数値プログラムに渡します。表を構成するための値が揃った時点で、装着された制御部は主定理のものに一致します。二つ目の数値プログラムの直前に二回の読み出しと一回のジャンプ、直後に一回のジャンプを記録します。

[Activity](../FastLDMI/Execution/Console/Activity.lean) は、上位の呼び出し記録から取り出した操作と、呼び出し元が受け取った結果です。操作の費用を指定する欄はありません。[Series](../FastLDMI/Execution/Console/Series.lean) でこれらを順に実行し、各結果を照合します。[Output](../FastLDMI/Execution/Console/Output.lean) が初期設定と本体の列をつなぎます。

[Console.Executes](../FastLDMI/Execution/Console/Execution.lean) は、入力から始まる制御部の実行と、同じ呼び出し記録に従って発行した命令の列を結び付けます。命令列の費用は各命令の費用和です。[equivalent](../FastLDMI/Execution/Console/Native.lean) は、元の計時付き実行と、同じ出力でこの和が元の時間に等しい実行の存在を同値にします。

[Console.Detailed](../FastLDMI/Execution/Console/Detail.lean) の `reduction` は、同じ実行記録に対して [Matoya 氏の四段の帰着を整数で実行する記録](MatoyaReplay.md) も一意に対応することを示します。どちらも同じ実行を詳しく記述しており、二つの記録の費用は合算しません。

[呼出しごとの命令列と費用](Roster.md) では、ルーチンの実行が発行した列を、寸法と体だけで型が決まる命令に変換します。制御命令を含め、元の各区間の計算時間が保たれます。
