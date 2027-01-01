# 子をまたぐ疎な行の作成と読取り

[FastLDMI.GuardRows](../FastLDMI/GuardRows.lean) を読み込むと、以下の補題を `FastLDMI.GuardRows` 名前空間で利用できます。対象は [Cells.cross](../FastLDMI/Window/Cells/Cross.lean) が内部節点に置く行列です。値と費用をともに保つ別実装を、主定理と同じ擬似コードの単位で照合しています。

## 何を保存するか

[従来のガード](../FastLDMI/Window/Cells/Write.lean) は、行と列が対象集合に入り、所属する子が異なるときだけ、その成分を見せます。ガードを直接評価する単独ルーチン `Cells.cell` の24単位を、通常の [Pulse.cell](../FastLDMI/Pulse/Matrix.lean) の7単位に読み替えると過少計上になります。次の実装では、行の作成中に判定を保存します。

1. [scan_ok](../FastLDMI/GuardRows/Mask.lean) は、ある子に属さない列の一覧を作る既存の走査に、同じ判定のビット書込みを含めます。初期費用3単位、各位置20単位で、一覧の順序も元と同じです。子ごとに1枚のビット表を共有します。`blank_cost` は全偽の表1枚を作る費用と、従来の共用零行を作る費用の一致です。
2. [makeLine](../FastLDMI/GuardRows/Build.lean) は対象の列だけを別の行領域へ書き、ビット表と行領域の二つの参照を保持します。領域の旧内容は任意です。`selected` と `selected_value` により、有効な列はコピーした列と一致し、元の成分が入っています。未使用の領域の値は参照しません。
3. [lookup_ok](../FastLDMI/GuardRows/Read.lean) では行と列の添字を受け取り、行の参照、ビット表の参照、ビットを読み、分岐します。真ならデータ参照と成分を読み、偽なら零を返します。どちらも6単位で、呼出しの1単位を含めた `read_eq` は通常の行列読取りと同じ値と時間です。[cross_eq](../FastLDMI/GuardRows/Match.lean) と `cross_read` は作成と読取りを元の行列に結びます。分割の正しさを追加仮定しません。

[Memory](../FastLDMI/GuardRows/Tree.lean) は各節点の新しい別領域に残っていた値を量化するための引数です。この木や、空の疎な行の全セルを事前に初期化する手順はありません。`view` は保持した参照の数学的な解釈です。[launch_eq と attach_eq](../FastLDMI/GuardRows/Install.lean) で部分木の両方の設置箇所に接続します。[book_eq](../FastLDMI/GuardRows/Request.lean) で全パケットを作った後に、[sequence_eq](../FastLDMI/GuardRows/Advance.lean) は直前の更新結果を次の設置へ渡します。`perform_eq` と `advance_eq` は、元の `Gliding.Convoy.perform` の返り値・累積費用と `Gliding.Convoy.advance` の実行関係をそれぞれ保存します。

## どこで読むか

| 読取り先 | 検証内容 |
| --- | --- |
| [再添字付けした行](../FastLDMI/GuardRows/Reindex.lean) | `mapped_ok` で添字表の読取り2回を含めて9単位。`copy_eq`、`rows_eq`、`root_eq` は元の1成分32単位のコピーと一致します。 |
| [窓内の作業表](../FastLDMI/GuardRows/Consumers.lean) | `load_eq` で `Layering.Tables.fresh` は二重ループで全成分を表へ書き込みます。`prepare_eq` で `Stride.prepare` が子の行列を読む `Spool.readCut` は範囲判定を含めて14単位です。`Spool.pack` は [Rack.frame](../FastLDMI/Rack/Frame.lean) で必要な帯だけを配置します。 |
| [タイルの行列積](../FastLDMI/GuardRows/Blocks.lean) | `tileCell_eq` は座標変換と零埋めを含めて1成分21単位。`square_ok` は一辺 `k` の密な正方行列の作成に `41*(k+1)^2` 以下を与えます。`castBlock_eq` と `fill_eq` はその表をカプセルに渡してから次のタイルへ進みます。 |
| [価格判定付き読取り](../FastLDMI/GuardRows/Gated.lean) | `crossed_contact` が `DTree.Tag.contact` の再添字付けと価格判定を含む32単位を保存します。`cache_eq` は根で密な表を作る `DTree.Root.cache` に接続します。[smallTable](../FastLDMI/DTree/View.lean) は [探索](../FastLDMI/DTree/Attempt.lean) に先立って各成分を書き出します。 |
| [Micro と Scan の行列命令](../FastLDMI/GuardRows/Entry.lean) | `micro_entry` と `scan_entry` では、引数評価を除いた組合せ命令の費用が7単位の読取りと残り3単位に一致します。 |

[TS2.Transfer.contact](../FastLDMI/TS2/Transfer/Product.lean) では [price](../FastLDMI/TS2/Transfer/Firm.lean) が価格判定を通った成分を `Pulse.cell` で読み、`Pulse.fill` で全成分を書き出します。その表が `TimeSplit.run` の第1の入力です。[DTree.Online.packed](../FastLDMI/DTree/Packet.lean) も、`Tag.contact` で価格判定した成分を含む [Tag.entry](../FastLDMI/DTree/Tag.lean) を要素ごとに呼び、`Index.table` で作業表を作ります。

[行列積自体の入口](../FastLDMI/MM/Run.lean) でも `Program.padded` は `resize` の2重の表作成で左右をそれぞれ書き出してから `power` に渡します。ここで述べた個別の置換は、全プログラムに対するメモリ配置や参照の共有関係の自動解析を含みません。
