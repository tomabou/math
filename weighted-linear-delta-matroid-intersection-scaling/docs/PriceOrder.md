# 価格整列の整数演算

`import FastLDMI.PriceOrder` の `PriceOrder.paid` は、負の価格や重複のあるリストも含め、元の `Gliding.sort` と結果・時間が一致する実行を与えます。長さを $m$ とすると、カウンタと計算中の自然数は $m+2$ 以下です。価格の大きさに前提を置きません。

- [Events](../FastLDMI/Audit/PriceOrder/Events.lean) の `Op` では、価格に対する命令は一要素の読出しと二つの値の比較です。各読出しには添字と値、比較には二つの添字・値と結果の真偽を記録します。`legal` が元の価格表との対応を検査します。この条件は実行の証明に使い、実行時には判定しません。
- [Bindings](../FastLDMI/Audit/PriceOrder/Bindings.lean) の `Grouped` と `Grouped.cost` が、各比較の直前にアドレス指定を含む二回の読出しがあることを示します。一組は 7 操作です。比較が $c$ 回なら価格の読出しはちょうど $2c$ 回で、$7c$ は総費用以下です。
- [Merge](../FastLDMI/Audit/PriceOrder/Merge.lean) と [Run](../FastLDMI/Audit/PriceOrder/Run.lean) は、各リストを実際に分割・併合する処理です。分割ごとに長さ $n$ から $h=\lfloor n/2\rfloor$ を一回求め、$h$ と $n-h$ を子に渡します。初回の長さもリストをたどって数えます。対数は上界 $19+110(\lfloor\log_2 m\rfloor+1)m$ の証明だけに現れます。$m=0$ のときも上界は 19 です。
- [Invariant](../FastLDMI/Audit/PriceOrder/Invariant.lean) の `invariant` は、同順位を含めて価格の大小関係を保つ変更で、記録中の価格値だけを書き換えればよいことを証明します。全ての読出し添字、分岐、カウンタ、結果と時間は不変です。

[Calls](../FastLDMI/Audit/PriceOrder/Calls.lean) の `classes`、`warm`、`point`、`stream`、`numbered` は、符号別の価格分類、前段階の順位、三角処理、探索候補、積の分割計画の各呼び出しへの代入です。`event_key` は前段階の順位と区切りに使う値が単一の添字 $t$ に対する $2t$ または $2t+1$ であることを確認します。

これらは高水準の単位操作モデルで実行を細分化した結果です。元の固定枠と操作数が一致し、比較の対象が各一要素であることを示します。
