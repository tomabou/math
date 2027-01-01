# 帰着で使う整数の大きさ

[主定理](../FastLDMI/Main.lean) の実行記録について、`r.Accounted J` の `reduction` は、下記四つの帰着プログラムの重み演算を検査した実行と元の実行を結びます。ここでの「検査」は Lean 上の証明に使う条件です。プログラムは上限を計算したり、入力が条件に違反したときに打ち切ったりしません。

## 結果

$N=1+n+x+y$、$W=\max_i |w_i|$ とします。公開重みを受け取ってから符号付き最適化を呼ぶまで、また最適化の答えを復号するときに、四つの帰着プログラムが重みの算術・比較に使うすべての入力と算術結果は、次の上限を満たします。

$$
q=z/1,\qquad z\in\mathbb{Z},\qquad |z| \le 1+421N(W+1).
$$

この範囲に、和の走査で使う各部分和を含みます。[上限の定義と四段の定理](../FastLDMI/ReductionAudit/Stages.lean) では `ceiling` と `stages` を参照してください。体の元は体上で演算します。最適化のスケーリング命令については、別に [Runs.operands](../FastLDMI/ScalarAudit.lean) と [Accounted.digit](../FastLDMI/Execution/Full/Bill.lean) を使います。

## どの実行を調べるか

[Semantics](../FastLDMI/ReductionAudit/Semantics.lean) の `Annotated` は Matoya 氏の [LDMI.Code.Exec](https://github.com/tomabou/WeightedLDMI/blob/4bf4af0f4c5ce31640b2c1701b77401517dd2573/LDMI/Execution.lean) の原子命令に `permitted` という条件を加えています。加算・減算では二つの引数と計算結果、比較では二つの引数、零の生成ではその値を調べます。この段階の命令に重みの二等分を許しません。配列の各要素と走査中の各呼び出しに同じ条件を課し、条件分岐は選ばれた枝をたどります。

* [erase](../FastLDMI/ReductionAudit/Erasure.lean) により、条件を消すと元の実行が得られます。`Safe` は、元の任意の実行にその条件を付けられることを述べます。結果、イベント列、記憶量の各欄に同じ `LDMI.Execution` の値を使います。
* [checked_iff](../FastLDMI/ReductionAudit/Splice.lean) は前処理の結果を後続処理に渡し、復号に使う情報を保持したまま、両側に条件を加えられることを示します。
* [annotated_iff](../FastLDMI/ReductionAudit/Pair.lean) は外側と内側の二重の呼び出し、[inspected_iff](../FastLDMI/ReductionAudit/Inspection.lean) は初期設定後の実行に対する同値性を示します。いずれも入出力と操作列を一切変更しません。

## 個別の範囲

1. `front` は両側で符号による[捻り集合の更新](../FastLDMI/ReductionAudit/Twist.lean) を行い、[費用の絶対値](../FastLDMI/ReductionAudit/Frame.lean) と [行列](../FastLDMI/ReductionAudit/Matrix.lean) を用意します。符号の判定と反転には $W$ が上限として使えます。
2. `prepare` では、対の費用は $W+W$ 以下です。[Accumulator](../FastLDMI/ReductionAudit/Accumulator.lean) の `partial_sums` は、未処理長に一項の上限を掛けたものと累積値の絶対値の上限との和を保ちます。[Sum](../FastLDMI/ReductionAudit/Sum.lean) がこの補題を実際の全要素和とマスク付き和に適用します。[Penalty](../FastLDMI/ReductionAudit/Penalty.lean) では最後の一の加算なども含めて検査します。マスク付き和で走査する添字の総数を $m$ とすると、内部寸法は $4m+1\le421N$ であり、$1+m(W+W)$ は上記上限に収まります。
3. `finish` の命令木では重みの算術・比較が現れません。[quiet_shape](../FastLDMI/ReductionAudit/Middle.lean) では選ばれない枝も調べます。
4. `back` では [復号](../FastLDMI/ReductionAudit/Return.lean) の際に入力の符号をもう一度調べます。[outer](../FastLDMI/ReductionAudit/Outer.lean) はこの検査をすべての選択結果について行います。

命令木の形、体の零判定と添字の表現については [Field.md](Field.md) を参照してください。
