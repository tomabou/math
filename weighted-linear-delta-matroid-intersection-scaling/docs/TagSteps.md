# Tag の行列成分の読取り

[FastLDMI.TagSteps](../FastLDMI/TagSteps.lean) は [Tag.contactSteps と Tag.entry](../FastLDMI/DTree/Tag.lean) を、引数を持つ局所操作に展開する補足証明です。名前空間は `FastLDMI.TagSteps` です。公開名の一覧を下に示します。

## 読取り経路と料金

`CellOp` と `TermOp` は表の参照、添字、比較対象、整数や体の被演算子を保持します。`eval` が該当する一操作を行い、`events` がその操作の [Steps.Event](../FastLDMI/Execution/Steps/Events.lean) 列を与えます。`CellStep` と `Step` はそのほかに引数の取出し、タグ判定、分岐、保存などを記録します。局所操作に料金を指定する引数はありません。記録は実行を観察するための数学的な列です。分岐に使うのは直前の演算結果や保持したフラグであり、記録や費用は読み返しません。`Cell.result` と `Ledger.result` の費用は、実行した列の長さです。`Refines x y` は `x.value = y.value ∧ x.cost ≤ y.cost` を表します。従来の固定長の列の長さと比較し、使わなかった時間は埋めません。

|経路|両端があるときの接触の内訳|接触の上限|成分全体の上限|
|---|---|---:|---:|
|密な行列 `directEntry`|端点6、行列読取り7|13|73|
|番地表あり `pricedEntry`|端点6、番地2件8、価格2件8、整数加算と零判定と分岐3、行読取り7または零1|32|92|
|元の番地を保持 `rawEntry`|端点6、価格2件8、整数加算と零判定と分岐3、行読取り7または零1|24|84|

左の端点がないときの接触は3、右だけがないときは6です。価格和が零のときの行読取りは呼出し1と [GuardRows.lookup](../FastLDMI/GuardRows/Read.lean) の6です。マスクが偽ならデータ成分にはアクセスしません。価格条件とマスクをともに満たす経路だけが指定の1成分を読みます。

成分全体では、左右の `decode` が各10以下、接触の後で `base` が10以下、正逆の `signal` が各12以下、`finish` が6以下です。合計は接触の費用に高々60を加えた値です。両端の判定ではタグ、位置、先頭番号との一致フラグを保持し、補正や符号決定に再利用します。これにより名目の `32 + 60 = 92` に収まります。

## 適用範囲

密な行列や価格、先頭、番地などの引数は既にある表を表します。表へのアクセスは記録に含めています。任意の関数の評価を表の参照に置き換える主張はしません。番地表を使わず元の番地を保持する経路では、`Position e i p` が論理的な位置 `i` と物理番地 `p` の関係を表します。根では同じ番号で、`DTree.below` で部分型に制限するたびに元の番号がそのまま使えます。`rawEntry` は保持した2番地を受け取り、写像 `e` は受け取りません。`raw_entry` の2つの `Position` 前提は渡した番地が当該端点の番地であることを表します。

実際の [DTree.branch](../FastLDMI/DTree/Branch.lean) は `Registry.build` と [Wire.prepare](../FastLDMI/DTree/Prepare.lean) の結果を [DTree.invoke](../FastLDMI/DTree/Invoke.lean) に渡し、両者の費用を加算します。そこで使う `E` は4成分の [bar](../FastLDMI/DTree/Probe.lean)、`F` は `Wire.two` が2回の `Index.fill` で作る2行です。残る行列 [DTree.crossed](../FastLDMI/DTree/Climb.lean) は `priced_entry` と `raw_entry` が参照する対象です。

[Registry.head](../FastLDMI/DTree/Registry.lean) は行ごとに保存済みの先頭番号の欄です。`TermOp.head` は指定されたラベルのこの欄を読みます。[Registry.fresh_build](../FastLDMI/Execution/Typed.lean) が、ラベル表と空の領域への各行の書込みを含め、[Registry.build](../FastLDMI/DTree/Records.lean) の全行と費用に接続します。先頭を探す処理はこの構築段階の `Registry.part` に含まれます。

行データの表現条件は `GuardRows.view r = s.item.low.B` または `GuardRows.view r = u.B` です。行の設置、更新、実際の行列との対応は [GuardRows](GuardRows.md) を参照してください。末尾の利用先の定理は、実際のループで内側の読取りを差し替えた比較です。外側のループ、タグの作成などの料金を従来の式から引き継ぎます。元の実行関係や上界定理は変更しません。

## 公開補題の対応表

依存欄には、直接使用するこの補足の補題と主な定義・外部補題を示します。基本的な等式変形や算術は省いています。各見出しは該当ファイルにリンクしています。

### [Contact](../FastLDMI/TagSteps/Contact.lean)　接触の分岐と行の読取り

読み込むモジュールは `GuardRows.Gated`、`DTree.Tag` です。

|公開補題|直接の依存|内容|
|---|---|---|
|`contact_price`|`Tag.contactSteps`|名目上の接触は32。|
|`touch_events`|`touch` `GuardRows.lookup`|実行列が呼出しと既存の行読取り列に一致。|
|`touch_exact`|`touch_events` `GuardRows.read` `Pulse.invoke`|行読取りと返り値・実費が一致。|
|`touch_cell`|`touch_exact` `GuardRows.read_ok`|読取り結果は対応する成分で実費は7。|
|`touch_reads`|`touch` `Cell.entries`|マスクによる成分の読取り番地と省略を判定。|
|`prepend_count`|`prepend` `Cell.events`|前置した操作列の費用を加算。|
|`prepend_reads`|`prepend` `Cell.entries`|前置した操作列の成分番地を連結。|
|`check_ticks`|`check` `CellStep.events`|番地変換と価格判定は19。|
|`check_active`|`check` `CellOp.eval`|通過条件は変換後の2価格の和が零。|
|`gated_present`|`prepend_count` `check_ticks` `check_active` `touch_cell`|両端がある場合の実費は32か26。|
|`gated_reads`|`prepend_reads` `check_active` `touch_reads`|通過とマスクを満たす場合だけ該当成分を読む。|
|`absent`|`gated` `options` `zero`|欠けた端点によって3か6となり成分を読まない。|
|`gated_bound`|`contact_price` `gated_present` `Tag.gated`|価格付き接触の値を保持し費用は増えない。|
|`direct_bound`|`direct` `Tag.contact`|密な表からの接触の値を保持し費用は増えない。|
|`crossed_bound`|`gated_bound` `GuardRows.crossed_contact` `GuardRows.gated_eq`|設置済みの行から DTree.crossed 上の接触を実装。|

### [Address](../FastLDMI/TagSteps/Address.lean)　番地の継承と参照順

読み込むモジュールは `TagSteps.Contact`、`DTree.Stem` です。

|公開補題|直接の依存|内容|
|---|---|---|
|`position_root`|`Position`|根の番地は元の番号。|
|`position_below`|`Position` `DTree.below`|部分型に移る際に保持した物理番地がそのまま使える。|
|`raw_ticks`|`rawCheck` `CellStep.events`|番地のある場合の価格判定は11。|
|`raw_active`|`rawCheck` `CellOp.eval`|保持した番地の2価格の和が零なら通過。|
|`raw_present`|`prepend_count` `raw_ticks` `raw_active` `touch_cell`|両端がある場合の実費は24か18。|
|`raw_refines`|`raw_present` `gated_present` `Position`|保持した番地を使って番地表の参照を省ける。|
|`Refines.trans`|`Refines`|値の一致と費用比較を合成。|
|`raw_crossed`|`raw_refines` `crossed_bound` `Refines.trans`|保持した番地から DTree.crossed 上の接触を実装。|
|`prepend_prices`|`prepend` `Cell.prices`|前置した操作列の価格番地を連結。|
|`touch_prices`|`touch` `Cell.prices`|行読取りの途中で価格は再参照しない。|
|`gated_prices`|`prepend_prices` `touch_prices`|価格の参照順は変換後の左、右。端点が欠ける場合は参照なし。|
|`raw_prices`|`prepend_prices` `touch_prices`|価格の参照順は保持した左、右。端点が欠ける場合は参照なし。|
|`raw_reads`|`prepend_reads` `raw_active` `touch_reads`|価格条件とマスクが許す場合だけ物理番地の1成分を読む。|

### [Decode](../FastLDMI/TagSteps/Decode.lean)　端点の復号と補正

読み込むモジュールは `TagSteps.Contact` です。

|公開補題|直接の依存|内容|
|---|---|---|
|`decode_bound`|`decode` `Stage.events`|端点の復号は最大10。|
|`decode_stop`|`decode` `TermOp.eval` `Tag.stop`|復号した端点の位置が一致。|
|`signal_bound`|`signal` `Stage.events`|片方向の補正は最大12。|
|`signal_eq`|`signal` `decode` `TermOp.eval` `Tag.alert`|先頭との一致フラグを用いて片方向の補正を復元。|

### [Ledger](../FastLDMI/TagSteps/Ledger.lean)　成分の計算と合算

読み込むモジュールは `TagSteps.Decode`、`TagSteps.Contact` です。

|公開補題|直接の依存|内容|
|---|---|---|
|`arm_eval`|`arm` `TermOp.eval` `Tag.readF`|端点の有無による F の成分または零を復元。|
|`arm_count`|`arm` `TermOp.events`|この選択後の読取りは最大7。|
|`base_bound`|`base` `arm_count`|E、F、接触のいずれかを選ぶ費用は最大10。|
|`base_value`|`base` `arm_eval` `mainValue`|符号を適用すると成分の補正前の値に一致。|
|`finish_bound`|`finish` `Stage.events`|最後の演算は最大6。|
|`finish_value`|`finish` `Signed.realize`|必要な符号反転、正方向の減算、逆方向の加算を実行。|
|`complete_value`|`base_value` `signal_eq` `finish_value`|全段階をつなぐと補正済みの値を得る。|
|`complete_bound`|`decode_bound` `base_bound` `signal_bound` `finish_bound` `sum_bound`|接触以外の合計は60以下。sum_bound はこのファイル内の非公開の加算補題。|

### [Entry](../FastLDMI/TagSteps/Entry.lean)　元の成分との比較

読み込むモジュールは `TagSteps.Ledger`、`TagSteps.Address` です。

|公開補題|直接の依存|内容|
|---|---|---|
|`contact_nominal`|`Tag.contact`|全ての端点の組で名目費用は32。|
|`entry_nominal`|`contact_nominal` `Tag.entry`|全てのタグの組で名目費用は92。|
|`complete_refines`|`complete_value` `complete_bound` `Tag.entry`|接触での値一致と費用比較を成分全体に拡張。|
|`direct_entry`|`complete_refines` `decode_stop` `direct_bound`|密な表の成分について値一致と費用比較。|
|`priced_entry`|`complete_refines` `decode_stop` `crossed_bound`|番地表と設置済みの行による成分について値一致と費用比較。|
|`raw_entry`|`complete_refines` `raw_crossed`|保持した2番地と設置済みの行による成分について値一致と費用比較。|
|`direct_cost`|`direct`|密な表の接触の実費は最大13。|
|`gated_cost`|`gated_present`|番地表を使う接触の実費は最大32。|
|`raw_cost`|`raw_present`|保持番地を使う接触の実費は最大24。|
|`direct_entry_cost`|`complete_bound` `direct_cost`|密な表の成分全体は73以下。|
|`priced_entry_cost`|`complete_bound` `gated_cost`|番地表を使う成分全体は92以下。|
|`raw_entry_cost`|`complete_bound` `raw_cost`|保持番地を使う成分全体は84以下。|

### [Clients](../FastLDMI/TagSteps/Clients.lean)　実際のループと利用先

読み込むモジュールは `TagSteps.Contact`、`DTree.Dynamic`、`TagSteps.Address`、`DTree.Blocks`、`DTree.Detect`、`DTree.Fruit`、`DTree.Ports`、`TagSteps.Entry`、`DTree.Sample`、`DTree.Packet` です。

|公開補題|直接の依存|内容|
|---|---|---|
|`Refines.after`|`Refines`|同じ後処理と料金加算を両辺に適用可能。|
|`fill_loop`|`Blocking.Emit.fillLoop`|各要素の比較を実際の書込みループへ帰納的に移す。|
|`fill_refines`|`fill_loop` `Index.fill`|初期費用を含む1次元表への書込みでも成立。|
|`table_refines`|`fill_refines` `Index.table`|行ごとに書き込む2次元表でも成立。|
|`accum_loop`|`Index.accum`|各項の比較を実際の総和ループへ帰納的に移す。|
|`total_refines`|`accum_loop` `Refines.after` `Index.total`|呼出し費用を含む総和でも成立。|
|`at_store`|`position_root` `raw_refines` `Refines.trans` `gated_bound`|根に設置した行の価格付き接触を実装。|
|`cache_refines`|`at_store` `table_refines` `Refines.after` `Root.cache`|根の全成分を物理番地から作成。表以外の料金7を保持。|
|`access_refines`|`at_store` `Refines.after` `Root.access`|根の2端点の照会に適用。接触以外の料金22を保持。|
|`ray_refines`|`gated_bound` `fill_refines` `Refines.after` `DTree.emitRay`|行の出力に適用。各回の接触以外の料金19を保持。|
|`ports_refines`|`crossed_bound` `Refines.after` `Match.read`|ポートの照会に適用。接触以外の料金42を保持。|
|`blend_refines`|`priced_entry` `total_refines` `Refines.after` `Online.blend`|部分集合上の総和に適用。各回の成分計算以外の料金15を保持。|
|`sample_refines`|`priced_entry` `total_refines` `Refines.after` `Online.testRow`|検査行の総和に適用。各回の成分計算以外の料金22を保持。|
|`packed_refines`|`priced_entry` `table_refines` `Refines.after` `Online.packed`|初期スロットの表作成に適用。各回の成分計算以外の料金28を保持。|

