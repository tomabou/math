# 端点ブロックの読み出しと書き戻し

[FastLDMI.BlockFrame](../FastLDMI/BlockFrame.lean) の公開名は `FastLDMI.Audit.BlockFrame` 以下です。[DTree.Root.frame](../FastLDMI/DTree/Blocks.lean) と [Tier.Maximum.frame](../FastLDMI/Tier/Maximum/Frame.lean) が、密なキャッシュから小さな正方ブロックと横長の行ブロックを作る処理を検査します。両ブロックの作成、呼出し前のキャッシュ作成、選択端点のリスト作成はそれぞれ別の課金です。

## どの成分を読むか

[Kernel と request](../FastLDMI/Audit/BlockFrame/Kernels.lean) には4通りの手続きがあります。端点の組があるときは、行または列の真偽値から組の一方を選び、端点側のタグを付けます。最大化で使うリストでは端点の格納済み添字に同じタグを付けます。横長ブロックの列は既存の軸添字をそのまま使います。これらの手続きに写像を計算する任意の関数を渡す引数はありません。

[Cell](../FastLDMI/Audit/BlockFrame/Cell.lean) の `cell` は、指定成分 $B[i,j]$ を行参照、次に成分の順で取得し、$0-B[i,j]$ を返します。端点の組が欠けたときは、真偽値を $0,1$ に変換し、列の値から行の値を引いて歪対称ブロック `bar 1`を作ります。横長ブロックでは両方を $0$ とします。この分岐はキャッシュを参照しません。

| 証明 | 内容 |
|---|---|
| [Run.exact](../FastLDMI/Audit/BlockFrame/Primitive.lean) | 各記録を1回の `Steps.Event` に対応させ、結果と長さを照合します。 |
| [cell_labels と cell_cost](../FastLDMI/Audit/BlockFrame/Cell.lean) | タグと分岐等の3操作、引数の生成各6操作、読み出しまたは定数の選択と減算・保存の15操作です。全分岐で元の `cellFee` に書かれた30ラベルと同じ列に写ります。 |
| [corner_cell、rows_cell、square_cell、side_cell](../FastLDMI/Audit/BlockFrame/Kernels.lean) | 四つのセル計算の返り値と費用を元の実装に合わせます。 |
| [absent、present、terminals](../FastLDMI/Audit/BlockFrame/Reads.lean) | 表全体について、読み出したキャッシュ成分のアドレスを呼出し順に列挙します。端点の組が欠けたときは空列です。他の二つでは各出力セルで1成分を読みます。 |

## 走査と合計

[scan_order と scan_result](../FastLDMI/Audit/BlockFrame/Walk.lean) は格納順にタスクを評価し、再帰から戻る逆順で一度ずつ結果を書き込み、`Index.fill` と同一の結果・費用を得ることを示します。1回の走査の固定分は初期化4と終端4です。各入力では本体のほかに7操作を実行します。[cells_written と rows_written](../FastLDMI/Audit/BlockFrame/Tables.lean) は、内側と外側それぞれで全添字を重複なく書くことを保証します。値関数は書込み後の配列の数学的表現です。実行履歴や読書き順のリストは検証用の観測です。

キャッシュの軸長を $n$、正方部分の軸長を $m$ とすると、内側の走査は各行で $8+37m$ または $8+37n$ 操作です。正方部分では各行につき呼出しと保存の5操作、横長部分では7操作を加えます。[exact_cost](../FastLDMI/Audit/BlockFrame/Bounds.lean) で、両方の外側の走査と20操作の受渡しを含めた総数は次式になります。

$$
[8+(20+37m)m] + [8+(22+37n)m] + 20
=36+(42+37(m+n))m.
$$

[Frames](../FastLDMI/Audit/BlockFrame/Frames.lean) の `root_eq` と `root_cost` は $m=2$ で元の `MM.Result` との等式と $268+74n$ 操作を与えます。`maximum_eq` と `maximum_cost` は選んだ $m$ 個の端点について同じことを示します。空の選択でも外側の走査2回と受渡しの36操作を計上します。

## 実呼出しへの代入

[submit_eq](../FastLDMI/Audit/BlockFrame/Submit.lean) は根の呼出しに、[capture_eq](../FastLDMI/Audit/BlockFrame/Capture.lean) と [exchange_eq](../FastLDMI/Audit/BlockFrame/Exchange.lean) は最大化の呼出しに代入し、処理全体の `MM.Result` の等式を示します。両方の入力は [Root.cache](../FastLDMI/DTree/Blocks.lean) が `Tag.gated` を各成分で評価して作った密な表です。最大化では [Maximum.list](../FastLDMI/Tier/Maximum/Emit.lean) の出力も使います。代入後にも元のキャッシュとリストの作成費はそれぞれ一度加算されます。キャッシュを作る側のガード付き読み出しは [TagSteps](TagSteps.md) の範囲です。
