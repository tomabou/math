# 最短増加探索の行列を更新する費用

[FastLDMI.OverlaySteps](../FastLDMI/OverlaySteps.lean) をインポートします。補題は `FastLDMI.Audit.OverlaySteps` 内にあります。対象は `DTree.Match.search` と `HI.Code.shortest` が使う行列の初期化、挿入、削除です。

行列の全要素を毎回複製すると、少数の行と列だけが変わる場合の時間評価が成立しません。[この実装](../FastLDMI/Audit/OverlaySteps/Refresh.lean) は頂点ごとに最後の更新時刻、行への参照、列への参照を保ちます。読み出しは二つの時刻を読み、比較と分岐を一回ずつ行い、新しい側の参照とその先の一要素を読みます。同時刻なら行を選びます。[fetch_exact](../FastLDMI/Audit/OverlaySteps/Loops.lean) が、この六操作で表現中の行列の指定要素を得ることを示します。

## 実行と照合

各手続きの `Log` は返り値と基本操作列を持ちます。時間は列の長さです。`Realize.run` は実データで分岐し、[Realize.value と Realize.time](../FastLDMI/Audit/OverlaySteps/Codec.lean) が結果と長さを同じ `HI.Code.Cell` の意味および時間と照合します。実行時に `Format.view` で行列全体を生成する必要はありません。

| 処理 | 確認する補題 |
| --- | --- |
| 初期化 | [search_init](../FastLDMI/OverlaySteps.lean) では、入力を一要素ずつ読む二重ループとゼロ配列の作成が、実際の `search` 呼出しの費用に含まれます。初期時刻には探索の初期レベル配列を共有できます。 |
| 変更箇所の選択 | [record_exact](../FastLDMI/Audit/OverlaySteps/Flags.lean) が各頂点のビットと合計数を一度の走査で作ります。判定には [insertMark と deleteMark](../FastLDMI/Audit/OverlaySteps/Marks.lean) を使います。 |
| 行と列の更新 | [update_exact](../FastLDMI/Audit/OverlaySteps/Refresh.lean) が `refreshTime` との一致を示します。各頂点の管理情報を処理し、選ばれた頂点でだけ行と列をそれぞれ一回走査します。[shared](../FastLDMI/Audit/OverlaySteps/Fresh.lean) は、残りの頂点では元の行・列の参照を保持できることと、ループ共通部分を除く十二操作を確認します。 |
| ピボット計算 | [insert_exact と delete_exact](../FastLDMI/Audit/OverlaySteps/Main.lean) が `insertMatrix` と `stripMatrix` の結果・時間を照合します。[Pivot](../FastLDMI/Audit/OverlaySteps/Pivot.lean) の各要素の計算は、読み出し、添字の比較、体の演算などに分解され、[除算と逆元](../FastLDMI/Audit/OverlaySteps/Scalar.lean) は零判定を先に行います。 |
| 呼出し側 | [insert_in_open と insert_in_tie](../FastLDMI/Audit/OverlaySteps/Parents.lean) は二つの挿入先で子の時間が親の時間に含まれることを示します。[Sweep.run_exact](../FastLDMI/Audit/OverlaySteps/Sweep.lean) は残す組を判別するビット検査、分岐、複数の削除を含めて `HI.Code.delete` の時間と一致します。 |

新規配列の中身は任意です。[boot_fresh、insert_fresh、delete_fresh](../FastLDMI/Audit/OverlaySteps/Whole.lean) と `Sweep.identical` で、変更前のメモリの中身が結果にも操作列にも影響しないことを証明します。各更新で新しい管理表を作り、変更される行と列には新しい配列を割り当てます。古い配列は読み取り専用で、参照の受け渡しは定数個の操作です。

この補足は上記の子手続きに対するものです。個別の時間は既存の親手続きが計上しているため、全体の上界に二度加算しません。
