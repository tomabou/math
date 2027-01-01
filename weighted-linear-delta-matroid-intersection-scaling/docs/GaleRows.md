# 局所探索の行・列と既定値の零

[Gale.trim](../FastLDMI/Gale/Trim.lean#L38) は、リスト `r` に載る列を全行について書き、次に `r` に載る行を丸ごと書きます。両添字がともに `r` の外にある成分は数学上は零です。[FastLDMI.GaleRows](../FastLDMI/GaleRows.lean) は、この領域の初期化を省いたまま同じ探索を実現できることを示します。以下の補題は `FastLDMI.Audit.GaleRows` にあります。

## 初期値を任意にした実装

作業領域 [Page](../FastLDMI/Audit/GaleRows/Columns.lean) には、添字ごとに1ビットと、互いに独立に書き込める行を用意します。データとビットの初期値はともに任意です。行と列で同じビット表を使います。

* [columns_time](../FastLDMI/Audit/GaleRows/Columns.lean#L29) は、各行で対象列を書き、その行のビットを偽にする実装を検査します。上書き前の成分を読まず、[write_time](../FastLDMI/Audit/GaleRows/Write.lean#L39) で行あたり1単位を確保します。
* [rows_time](../FastLDMI/Audit/GaleRows/Rows.lean#L24) は、指定された各行を新しく作り、その行のポインタと真のビットを書きます。[build_cost](../FastLDMI/Audit/GaleRows/Build.lean#L32) で両走査の合計が元の時計と一致します。空リストと重複する添字も扱います。
* [lookup](../FastLDMI/Audit/GaleRows/Read.lean#L17) は2ビットの論理和が真のときだけ行ポインタと体要素を読みます。偽なら零を返します。どちらも6単位で、呼び出しを含む7単位が通常の `Pulse.cell` と一致します。[patch_guard](../FastLDMI/Audit/GaleRows/Patch.lean#L43) は未使用の成分が元のまま残り、この読取りでデータにアクセスしないことを示します。

## 探索との接続

[corrected_exact](../FastLDMI/Audit/GaleRows/Contact.lean#L44) は、[Scan.Machine.Code.cell](../FastLDMI/Scan/Code/Contact.lean#L24) が使う2回の読取りと、体の積・差を照合します。添字と係数の計算も含みます。[patch_contact](../FastLDMI/Audit/GaleRows/Input.lean#L15) が準備済みの表を渡す場合です。

[run_iff](../FastLDMI/Audit/GaleRows/Run.lean#L23) は、任意の作業領域に対して `Gale.Run` と同じ順序の出力リスト、残集合、所要時間を与えることを示します。[Dale.graph](../FastLDMI/Dale/Arrange.lean#L24) の内部の `Gale.Run` にそのまま適用できます。さらに `Gale.SetUp` のもとで、[traced_iff と bounded](../FastLDMI/Audit/GaleRows/Run.lean#L33) は [探索の操作列](../FastLDMI/Execution/Steps/Gale.lean) を使う版にも接続し、同じ上界 `55000*(d.len+1)*(r.length+1)` を保ちます。操作の種類が変わるため、一致させるのは返り値と費用です。この補強は上記の作業領域を使う高水準の擬似コードを対象とします。
