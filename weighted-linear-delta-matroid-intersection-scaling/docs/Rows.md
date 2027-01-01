# 部分木の管理表を有限配列で実行する

[RowAudit.lean](../FastLDMI/RowAudit.lean) をインポートします。補題は `FastLDMI.Global.Slate.Rows` 内にあります。

[Slate.Index](../FastLDMI/Global/Slate/Index.lean) の仕様は `V → ℕ → A` と書かれています。実際に使うのは `v.len` 行、それぞれ長さ `v.len + 1` の配列です。[Table](../FastLDMI/Execution/Rows/Create.lean) は列を `Fin (v.len+1)` に制限します。`limit` は仕様とこの表を比較するための写像です。実行中に無限の配列を生成する必要はありません。

| 処理 | 結果とコストを結ぶ補題 |
| --- | --- |
| 確保と初期化 | [create_exact](../FastLDMI/Execution/Rows/Create.lean) が各行を作る処理に置き換えます。合計は $4+n(19+5n)$ 以下で、$n=\texttt{v.len}$ です。 |
| 読み出しと書き込み | [get_exact, set_exact](../FastLDMI/Execution/Rows/Access.lean) が、行の参照とそのセルに順にアクセスする実装と一致することを示します。読み出しは七単位、更新は十三単位です。 |
| 有効な列 | [serves_iff](../FastLDMI/Execution/Rows/Permit.lean) は列の上限と、任意の内容の表に対する有限配列での操作可能性との同値を示します。[Widths](../FastLDMI/Execution/Rows/Widths.lean) と [Entries](../FastLDMI/Execution/Rows/Entries.lean) が各呼び出しにおける範囲を与えます。 |
| 登録と探索 | [book_search](../FastLDMI/Execution/Rows/Joint.lean) は、旧部分木の登録結果をそのまま次の探索に渡します。各段の時間が一致し、登録後に行う探索は $510(n+1)^2$ 以下です。 |
| 選択したデータの取り出し | [consume](../FastLDMI/Execution/Rows/Joint.lean) は有限なビット表と登録表から読む二つの走査を接続します。 |
| 更新 | [atLeaf_eq](../FastLDMI/Execution/Rows/Turn.lean) と [emit_ok](../FastLDMI/Execution/Rows/Emit.lean) は条件付きの登録、各子の読み出し、計算済みデータの挿入を扱います。 |

[Ticket](../FastLDMI/Execution/Rows/Ticket.lean) では、もとの各項に範囲の証明だけを添えます。添字は格納済みの自然数で、証明は実行時に消去できます。比較用の表に使う [get](../FastLDMI/Execution/Rows/Access.lean) は範囲を探索するループも分岐も持ちません。
