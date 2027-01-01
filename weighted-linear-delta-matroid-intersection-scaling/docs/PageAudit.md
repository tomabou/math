# ページ表を降順で書く処理の費用

[FastLDMI.PageAudit](../FastLDMI/PageAudit.lean) の補題は `FastLDMI.PageAudit` にあります。対象は [Row.loadPages と Row.pack](../FastLDMI/Blocking/Pipe/Tier/LitePageLoad.lean) の費用を使う具体的な箇所です。

## 一覧はどこから来るか

[stocked と prepaid](../FastLDMI/PageAudit/Bid.lean) は `Swift.Face.pilot` で使うレベル数・幅・マスクをそのまま使います。[train](../FastLDMI/Audit/Peak/Train.lean) は高いレベルから順に一覧を作り、最後にソース用の一覧を置きます。`Hardware.warmup` の範囲内で、各層の設置費と返却費を残したままこれを準備できます。同じ一覧を両列で共有します。

## 1行を格納する費用

[walk](../FastLDMI/PageAudit/Scan.lean) は次のレコードを取り、[materialize](../FastLDMI/Audit/Peak/Load.lean) で指定された位置だけを新しいページに書き、そのページの参照を表に置きます。リストの先頭から各レベルの位置を繰り返し探す処理はありません。幅を `w`、レベル数を `k` とすると、1ページの処理は空の場合も `20 + 14*w` 以下です。外側の各反復は12操作で、最後のソース用レコードの取得は6操作です。`walk_ok` と `within` は、`w ≥ 1` かつ `k ≥ 1` のとき全体に12を加えても `3 + k*(32*(w+1)+3)` 以下と示します。

[pack_cost](../FastLDMI/PageAudit/Store.lean) はこの余裕から基底配列の確保、カウンタの初期化と最終判定を支払います。ソースの支持判定には、最後のレコードを [lightRun](../FastLDMI/Execution/Control/Presence.lean) に渡します。新しい領域の旧内容は任意です。`Same` は基底、ソースのフラグ、各ページのフラグと有効成分を比較します。`same_read` と `same_bits` は、未使用セルの値が違っても成分の読取りと支持判定が一致することを保証します。

## 利用先

* [terminal と poll_ok](../FastLDMI/PageAudit/Bid.lean) は、入札の有無を調べる処理と、その後の `offerTest` に接続します。後者は格納済みの右列の支持判定を使い、結果と費用が元の分岐に一致します。
* [file_ok と serve_ok](../FastLDMI/PageAudit/Scale.lean) は、数値サービスの返した表と要求列のリストを使って、受信箱を順に更新します。サービス自体の費用を両側に含めます。
* [scale_ok](../FastLDMI/PageAudit/Scale.lean) は、係数がゼロなら既存の参照を返します。それ以外では先に差分を密な配列に書き、その配列を格納します。両分岐で得られる行を以後の入力として使えます。

以上は各処理の既存の上限を使う局所的な実装の照合です。実行全体の記憶領域の割当てや回収を追跡する定理は含みません。
