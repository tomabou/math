# 探索の一回分を実行する処理

[FastLDMI.TrailWorker](../FastLDMI/TrailWorker.lean) は `TJ.Cull.worker` と同じ入力を取り、返答と原始操作の列を返します。[worker_iff](../FastLDMI/TrailWorker/Actual.lean) は、元の関係が返答 `y` と時間 `t` について成り立つことと、実行結果が `y` で列の長さが `t` であることの同値です。空の記録や想定外の形にも適用できます。`actual` は指定したゼロ判定を使う実装と元の関係の等式、`standard_worker` は体の既存の等値判定をゼロ判定に使った場合の等式です。`bound` で元の `Handles` の定数300が保たれます。

* [inspect と hand](../FastLDMI/TrailWorker/Actual.lean) は外側のタグで三つの経路を選びます。二重の `lift` では、小さい方の端点から読み始めます。単独の読取りでは1ビットを作り、それ以外ではラベルなしで表を返します。
* [parse_eq](../FastLDMI/TrailWorker/Parse.lean) は木と開始位置を直接復元します。[係数と長さ](../FastLDMI/TrailWorker/Fulfill.lean) は式の走査、符号反転、除算前のゼロ判定を含みます。[分岐の準備](../FastLDMI/TrailWorker/Split.lean) ではマスク、列番号、行列の値を読みます。未対応の記録では3段までの先読みと既定の末端の返却に20操作を使い、右の記録の形が合わない分岐ではこの処理を呼びます。
* [fulfill_eq](../FastLDMI/TrailWorker/Fulfill.lean) は、元の行列の [各欄の走査](../FastLDMI/TrailWorker/Scan.lean)、[木の採点](TrailSteps.md)、[出力ラベルの選択](../FastLDMI/TrailWorker/Collect.lean)、[表の書込み](../FastLDMI/TrailWorker/Tables.lean) を結びます。採点は左から、ラベルの組立ては先頭への追加を使うので右から再帰します。ラベルの選択には、実際に得た逆順のビット列を反転して使います。
* [independent](../FastLDMI/TrailWorker/Tables.lean) は表の確保時の任意の内容について、全添字を書いた後の値とイベント列が等しいことを示します。空集合や零関数は、未読領域を表すために使えます。先に全領域を初期化する必要はありません。

証明の対象は1回の探索とその経過時間です。記録を作った外側の比較手続きの実行は `worker` の入力を得る段階に属します。番号、集合、行列は、元のモデルどおり順序表または添字で直接参照できる配列として扱います。返り値を記録した数学上のリストを、実行中の判断に使う処理はありません。
