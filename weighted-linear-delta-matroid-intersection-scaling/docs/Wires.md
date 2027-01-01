# 手続きの返り値と費用を同時に導く

[主定理](../FastLDMI/Main.lean) の [`Wires.Driven`](../FastLDMI/Execution/Wires/Public.lean) は、任意の実行記録について、実際に選ばれた手続きの中身を調べるための結論です。対象は [`Listing.Label`](../FastLDMI/Execution/Listing/Label.lean) の11種類で、引数には重み表への参照や処理区間などが含まれることがあります。

[発行する命令列の一意性](Console.md) では、呼び出し元で要求の種類から静的に定まるコードを実行し、どの手続きを選んでどの引数を渡すかまで指定します。以下の規則は、選ばれたそれぞれの手続きの実行方法を定めます。

## 命令の値をそのまま渡す

[Port](../FastLDMI/Execution/Wires/Port.lean) は入力を受け取る呼び出し口を列挙しています。`Port.issue` は入力から番地と引数を作り、そこに置かれた時間モナドの計算の値を返します。同時に、その番地に渡した実引数を1項だけ記録します。`issue_exact` が値と列の対応、[call_cost](../FastLDMI/Execution/Wires/Cost.lean) が費用の一致です。

[Line.run](../FastLDMI/Execution/Wires/Line.lean) は直線状の命令列を実行し、返り値と発行した命令を対で返します。積の射影や組み合わせは既に得た値の行き先を表します。この配線で表の要素を読んだり、算術や比較をしたりすることはできません。パラメータを読む命令は1回の読み込みを記録します。整数の初期値とフラグはリテラル命令です。算術は `Machine.Prog` のプログラムを通り、[primitive_cost](../FastLDMI/Execution/Wires/Cost.lean) が発行した各イベントの総数と照合します。復号の成功を要求する `domain` は入力型の制限です。制御に必要なタグの検査、分岐、読み取りなどを使う箇所では、[unpack](../FastLDMI/Execution/Wires/Request.lean) のように個々の命令を記録します。

[Loop.Runs](../FastLDMI/Execution/Wires/Loop.lean) の各反復は、現在の状態から処理した内容を判定と次の動作の両方に渡します。1回の分岐の後に選んだ道だけをたどります。導出は有限です。[Driver](../FastLDMI/Execution/Wires/Driver.lean) は、直線プログラム、初期処理付きループ、先行する計算の結果を使う継続を扱います。`Driver.Runs.single` は、固定したプログラムと入力に2つの成功する導出があるなら、出力と発行した命令列がともに等しいことを示します。

## 算術命令だけを取り出して確かめる

実際の手続きに用いる [Net](../FastLDMI/Execution/Direct/Network.lean) は、算術部分を[数値命令の構文](ScalarMachine.md) で持ちます。各命令にその仕様関数や所要時間の上界を引数として与える必要はありません。[exact_scalar](../FastLDMI/Execution/Direct/Exact.lean) が出力とイベント列を結び付けます。さらにループと継続を変換した [Device](../FastLDMI/Execution/Direct/Device.lean) で実行し、`service_exact` により、ある出力と費用で元の手続きが実行できることと、同じ出力と費用でこの実行規則を満たせることを同値にしています。

## 二つのループ

|処理|状態と判定|元の実行との対応|
|---|---|---|
|[ページ拡張](../FastLDMI/Execution/Wires/Resize.lean)|現在の幅、ページ、カウンタを保持します。新しい幅を拡張処理と次の状態で共有し、旧カウンタと新カウンタを比較します。|[各段の一致](../FastLDMI/Execution/Wires/ResizeStages.lean) と [Resize.exact_run](../FastLDMI/Execution/Wires/ResizeLoop.lean)|
|[再試行](../FastLDMI/Execution/Wires/Retry.lean)|探索状態、上限の根、奇偶フラグを保持します。上限が正であるという証明は実行時の状態から除いています。返答処理には[復号して実際に探索した結果](../FastLDMI/Execution/Wires/RetryStep.lean) が入ります。次の上限を求めるときは同じ回で得た値を使います。|[各段の一致](../FastLDMI/Execution/Wires/RetryStages.lean) と [Retry.exact_run](../FastLDMI/Execution/Wires/RetryLoop.lean)|

両方向の同値を示しているので、元の実行から発行命令を復元でき、新しい規則で得た実行にも元の正当性と停止性の結果を使えます。主定理の範囲外の入力で、すべての部分手続きが停止することは要求していません。

## 各呼び出しから全体へ

1. [build_exact](../FastLDMI/Execution/Wires/Build.lean) は全種類の手続き本体を変換します。[exact_cost](../FastLDMI/Execution/Wires/Cost.lean) は1回の呼び出しが出力と時刻を実現することと、その出力を返して発行した命令の費用和がその時刻になることを同値にします。
2. [Serves](../FastLDMI/Execution/Wires/Service.lean) は呼び出し元の手続き、入力、出力を使います。照合に用いる `target` は時刻を含みません。`paid` はその実行の費用が呼び出し元で計上した時間と一致することを示します。
3. [Block](../FastLDMI/Execution/Wires/Stream.lean) は上位の1操作に1区間を割り当てます。[Detailed](../FastLDMI/Execution/Wires/Segments.lean) は区間を順につないだ結果、区間数、費用の列そのもの、そして費用の総和について等式を与えます。重複した呼び出しも出現順に数えます。
4. [Driven](../FastLDMI/Execution/Wires/Public.lean) は[解析用データを取り除いた手続き表](ListingErase.md) を用います。実行時の引数を、この表に沿って同じ命令として読み替えても、1命令ごとの時間と命令列の射影が保存されます。[Transfer](../FastLDMI/Execution/Wires/Transfer.lean) はこれを元の実行、最適性、費用上界に結び付けています。

[局所計算](Locals.md) にも同じ考え方を適用し、[Aligned](../FastLDMI/Execution/Wires/Align.lean) が手続き呼び出しと局所計算の両方を実行順に並べます。各上位操作に対応する区間をつなぐと元の命令列が得られます。上位の記録と最終的な命令列を固定したとき、[この分割は一意](../FastLDMI/Execution/Wires/Unique.lean) です。

ここで扱う命令には時間モナドで実装した下位の処理が含まれます。その費用は当該処理の再帰や命令の展開から導きます。[計算モデル](Metering.md)、[行列手続き](Tables.md)、[返り値の受け渡し](Reuse.md) も参照してください。
