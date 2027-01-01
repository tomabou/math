# 連続する区間と二方向の行列更新

[FastLDMI.ClosedActions](../FastLDMI/ClosedActions.lean) は [ClosedCapsule](ClosedCapsule.md) の記録を価格更新とスプリントでも使います。名前空間は `FastLDMI.ClosedActions` です。二つの主定理は元の `Pulse` との等式なので、呼出し前後の値と時間の両方を保持します。

* [call_eq](../FastLDMI/ClosedActions/Call.lean) の右辺は `Tier.WeakPrice.call (Gliding.Weak.program β)` です。左辺の `call` は更新関数を引数に取らず、記録から実行します。
* [sprint_eq](../FastLDMI/ClosedActions/Sprint.lean) の右辺は `Global.Sprint.run` です。`runTwo` で得た値を `retouch` に渡し、新しい向きを示す記録を作ります。`act_eq` は同じ記録を二度使うとき、最初の結果の転置を二度目の入力とし、最終結果も転置することを示します。

## 価格更新における記録

[Route](../FastLDMI/ClosedActions/Route.lean) の `batch_eq` と `bySize_eq` は、区間ごとに前後の向きと中央の移動の記録を一つの `Saved` にまとめます。`width_eq` は実際に保存される幅が `min d d.sqrt + 1` であることを示します。元の幅の計算は `Flight.lookup` で計上されます。

[Runs](../FastLDMI/ClosedActions/Runs.lean) の `runs_eq` は、直前の移動量と残りの長さを使って続行するかを決めます。続行時は更新した価格、残りの長さ、更新済みの表を次の区間に渡します。記録は最低一つあり、`joins_le` は連結回数を再帰の上限で抑えます。

[Two](../FastLDMI/ClosedActions/Two.lean) の `two_eq` は、片方の色を処理して得た表で、次の色を処理します。`bindPair_eq` は二つの記録への参照を組にし、更新済みの表と一緒に返す処理を元の15操作に収めます。`lower_eq` と [perform_eq](../FastLDMI/ClosedActions/Perform.lean) がマスクの作成、表の読み込みと書き戻しに接続します。

## 適用時の費用

`execute_eq` は幅と記録だけを受け取る [compute](../FastLDMI/ClosedCapsule/Interpreter.lean) を区間ごとに呼び、得た行列を次に渡します。`execute_cost` の右辺は、各区間の実引数で計算した時間の和に連結ごとに5操作を加えたものです。`applyPair_cost` は二つの色の間の1操作も含めます。

`rotate_eq` ではこの組をリンク行列の両軸に適用し、`update_eq` では追加の行列にも一度適用します。`update_cost` がこの二つの呼出しの外側に計上する13操作には、4回の読取り、2回の呼出しと復帰、結果の確保、3回の書込み、返却が入ります。

`route`、`dual`、`pairResult` は元の関数型と対応させるための数学的な写像です。適用のたびに `execute` が記録を読み、その回の入力に対する費用を返します。`visited` や `charges` はこの費用の検査に使う列と集計です。元の更新手続きでこれらを生成する必要はありません。
