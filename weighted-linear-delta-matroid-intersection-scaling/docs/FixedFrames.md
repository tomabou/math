# 固定表探索の局所費用

[FastLDMI.FixedFrames](../FastLDMI/FixedFrames.lean) を読み込みます。以下は名前空間 `FastLDMI.FixedFrames` の定理です。元の探索手続きとタスクの定義には変更を加えていません。

[**first_run_iff と solve_run_iff**](../FastLDMI/Audit/FixedFrames/Nested.lean) は、[単発・反復の両タスク](../FastLDMI/Blocking/FixedTask.lean) について、任意の入力・答え・時間で、元の関係と詳細記録の答えと費用の一致を示します。ここには交代性や計算量仮定は要りません。

* [Core](../FastLDMI/Audit/FixedFrames/Core.lean) の局所命令は各1、下請けは実引数を持つ `Job` です。`dispatch` は返り値と費用を同じ計算から取り出します。最短路計算には [HI.Code.program](../FastLDMI/HI/Code/Main.lean) の実行証明を使います。記録は証明用で、実装にログ保存は要求しません。
* [search_count と search_ok](../FastLDMI/Audit/FixedFrames/Search.lean) は各分岐の局所命令数30と下請け込みの一致を証明します。共通部は枝刈りの準備5、軸長と開始添字8、探索の準備5、結果タグと分岐2です。失敗時は5スロットに空の答えを設定します。成功時は距離の取得・自乗・比較・分岐、短層呼出しまたは個数1の設定、5スロットの書込みです。集合スロットはマスクへの参照です。枝刈り・探索・短層計算の本体は別々の子実行です。
* [loop_ok](../FastLDMI/Audit/FixedFrames/Loop.lean) は停止、再帰、残量更新、マスクの生成と合成、ピボットを含みます。成功時の9は停止判定2、結果タグ1、状態更新への移行1、カウンタと残量の減算2、再帰1、保存した手の取得1、合成への移行1です。
* [Driver](../FastLDMI/Audit/FixedFrames/Driver.lean) と [Tables](../FastLDMI/Audit/FixedFrames/Tables.lean) は短層計算の各シェルを列順に実行します。定数12は表の構成やシェル処理に渡す12項目、10は軸を保持して渡す10項目または5個の二項組の書込み、9は設定レコードや呼出しの9項目です。[inline_complete](../FastLDMI/Audit/FixedFrames/Nested.lean) は展開後の記録に一括の `Job.block` が残らないことを示します。
* [ShellCode.Rows.typeset_ok](../FastLDMI/Audit/FixedFrames/Metadata.lean) は [Print.typeset](../FastLDMI/Blocking/Typeset.lean) の7走査分の加算を、各アドレスで表の参照を取り出し、行を読み、行を渡す3操作へ移します。パディングを含み、8番目の走査は元の `Dir.send` が行を読みます。9項目の出力レコードも各1スロットずつ数えます。

## 関連する固定加算

以下は照合先です。これらの手続きすべてを上の定理で展開するわけではありません。

| 対象 | 照合先 |
| --- | --- |
| `Engine.next` の10と7、`Tick.each` の7 | [decideNext_eq](../FastLDMI/Audit/CallTree/Decision.lean) と [iterate_ok](../FastLDMI/Execution/Steps/Driver.lean) の命令列 |
| `Curve.dimensions` の9 | [sizes_ok](../FastLDMI/Audit/Products/Powers.lean) の9個の累乗と9項目の書込み |
| `Adapt.start`、`normalize`、`Layers.externalSolve` の8 | [初期化](../FastLDMI/Adapt/Sparse.lean)、[正規化](../FastLDMI/Adapt/Pick.lean)、[入力の組立て](../FastLDMI/Blocking/RenameRun.lean) は8項目。表作成は `tabulate` や `translateRows` で別に課金 |
| `Layers.loop` と `panelRun` | [入力レコードからの取得](../FastLDMI/Blocking/Layers.lean) と [スカラー手続きの引数](../FastLDMI/Blocking/PanelProgram.lean)。各表の `tabulate` と `grid` を別に課金 |
| `Root.Machine`、`Deck`、`Probe` の5・6 | [機械の6項目](../FastLDMI/Blocking/Machine.lean)、[デッキの1節](../FastLDMI/Blocking/RootAdvance.lean)、[4引数を3組にする6書込み](../FastLDMI/Blocking/ProbeRun.lean)。探索や更新は子の費用を合算 |
| 2次元の読出しに現れる5 | [Sweep.mix](../FastLDMI/Sweep/Coefficients.lean)、[Adapt.spreadRun](../FastLDMI/Adapt/Spread.lean)、[Odd.rebaseRun](../FastLDMI/Odd/Rows.lean)、[Material.readCore](../FastLDMI/Material/Base.lean) は入れ子の `tabulate` の各セルで表・行・列の指定と行参照・要素の読出し。行全体の演算や比較は行いません |

この補足は高水準の呼出し規約とスロット単位の費用の検査です。引数に既存の配列やリストがあれば、その受渡しは参照1個です。下請け内部の反復はその手続きの実行定義で数えます。[ShellCode.Leaf](../FastLDMI/Audit/FixedFrames/Shell.lean) が再展開を止める箇所を列挙しています。
