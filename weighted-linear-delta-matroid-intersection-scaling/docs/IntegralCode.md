# 入出力側の整数演算と同じ実行記録

`import FastLDMI.IntegralCode`。以下の定理は `FastLDMI.IntegralCode` 名前空間にある。

* `executes_iff` は任意の `IntegerAlgorithm`、零判定、交代行列の入力、結果 `s`、時間 `t` に対し、公開述語 `Executes` と、整数演算版の実行記録 `r` が存在して `t = r.cost` となることの同値を示す。`evaluates_iff` は記録 `r` 自体を固定して成り立つ。したがって、解なしの場合も含めて、同じ記録から結果と時間を読める。
* `outer` は元の `front`、`prepare`、`finish`、`back` の四手続きを `compile (signed z)` で置き換え、同じ尺度処理に接続する。各 `LDMI.Code` 命令を一つずつ置換し、`control` が両分岐を含む制御構造の一致を証明する。これは定義段階での命令の解釈であり、入力ごとにコードを走査する手続きはない。
* 型を共有するため、重みスロットは `ℚ` の型を保つ。`slot b` は分子 `b : ℤ` と定数の分母 `1` の組を直接構成する。格納する可変データは整数一つである。`signed` の重み用加算・減算・比較は分子に対する整数演算であり、約分や有理数の演算を要求しない。初期値の 1 も `injectOne` で元の 5 イベントを使う。`emit_slots` は `prepare` が書いたスロットを `Whole.payload` に渡した時の値、サイズ、妥当性を証明する。この受け渡しは各要素の参照方法だけを変える。
* `signed_stages` は四手続きの実行中、各重み演算の引数と結果の絶対値が `1 + 421 * inputSize n x y * (maxWeight J + 1)` 以下で、半減命令を実行しないことを証明する。`ReductionAudit.permitted` の条件は証明上だけで使い、実行時の事後検査は行わない。尺度処理内部の半減は別途 `FastLDMI.ParityAudit` が扱う。

対象は単位コストの算術・比較モデルである。この結果は Lean 自体の実行速度や整数演算のビット時間に関する主張を含まない。
