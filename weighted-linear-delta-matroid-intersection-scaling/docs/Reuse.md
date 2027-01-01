# 計算済みの返り値を次の手続きに渡す

Lean の等式では同じ式を複数箇所で使えます。一度払った計算のどの出力を次に渡すかは、次のように中間結果を残す形のプログラムで検証しています。費用の式を別に評価する時間は、擬似コードの実行時間には入りません。

## 結果が複数の情報を含む例

- [inspect_exact](../FastLDMI/Audit/Reuse/Inspect.lean) は、圧縮後の長さ、座標表、走査用データを同じ `localize` の返り値から取り出します。長さは返り値の一部であり、もう一度集合を数える必要はありません。取り出したデータを使って走査し、その結果と座標表から報告を作ります。
- [arrange_exact と pour_exact](../FastLDMI/Audit/Reuse/Queue.lean) では、隣接表を作り、その表から入次数を数えます。キューに渡す隣接表もこれと同じです。表の構築、入次数の計算、キュー処理の費用と前後の操作を合計しています。
- [act_exact](../FastLDMI/Audit/Reuse/Wave.lean) では `Wave.enter` の後に続く二つの処理を明示しています。各処理の返り値を保存して次に渡し、返り値と費用の両方について従来の実行と一致することを示しています。

## さらに追うには

[行の生成](../FastLDMI/Execution/Typed.lean) の `fresh_rows`、[サイトの初期化](../FastLDMI/Audit/Sites/Setup.lean) の `setup_exact`、[整理](../FastLDMI/Audit/Sites/Clean.lean) の `clean_exact`、[行列手続きの開始](../FastLDMI/MM/Launch.lean) の `launch_eq`、[探索時の収集](../FastLDMI/Audit/Residual/DNS.lean) の `collect_eq` も参照できます。[上位の費用](GlobalCharges.md) と[ブロッキング内部の費用](../FastLDMI/BlockingPayments.lean) には、支払いと値の利用が異なる定義に現れる例があります。

これらは個々の擬似コードについての補助定理です。全体の出力と費用の対応は[主定理](../FastLDMI/Main.lean)、一つずつ順に切り出した区間は [Locals](Locals.md) と [Wires](Wires.md) を参照してください。
