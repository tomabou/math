# 論文と Lean の対応

[日本語論文](../paper/main-ja.pdf) · [English paper](../paper/main.pdf) · [主定理](../DetSumPIT.lean#L48-L93) · [検証手順](Verification.md) · [プロジェクトに戻る](../README.ja.md)

両言語版で節番号、定理番号、式番号は共通である。表の論文へのリンクは日本語版を開く。多くの宣言は `BoundedRank.PIT` 名前空間にあり、共通中心定理と計算モデルは [edmonds-coefficient-rank](../../edmonds-coefficient-rank/) を使う。

| 論文 | 宣言 | 対応する内容 |
| --- | --- | --- |
| [定理1.1と入力](../paper/main-ja.pdf#page=1) | [`fixed_sum_pit`](../DetSumPIT.lean#L48)、[`ValidInput`](../PITShape.lean#L29)、[`polynomial`](../PITShape.lean#L32) | 変数の係数だけにランクの仮定を置く。次数の異なる項は各項の使用位置を指定する。 |
| [補題2.1](../paper/main-ja.pdf#page=4) | [`formal_iff`](../PITLine.lean#L39)、[`sparse_minor`](../PITShift.lean#L146)、[`basis_minor`](../PITShift.lean#L184) | 無限体での評価と恒等性を結び、ランクを示す小行列式の各行を小さい支持で実現する。 |
| [定理3.2と付録A](../paper/main-ja.pdf#page=6) | [`cover_exists`](../../edmonds-coefficient-rank/BDReduction.lean#L125)、[`Journey.hits`](../../edmonds-coefficient-rank/BDSearch.lean#L79)、[`saturate_ok`](../../edmonds-coefficient-rank/WSJourney.lean#L81) | 有限テスト族の存在と、スコアを上げ尽くした中心の性質を既存のプロジェクトから使う。 |
| [補題4.1](../paper/main-ja.pdf#page=7) | [`joint_reg`](../PITResponse.lean#L60)、[`ratio_formula`](../PITResponse.lean#L177)、[`fits_ratio`](../PITResponse.lean#L112) | 幅 $sd$ の直和で、列の共通因子を除いた行列式を応答行列の成分で表す。 |
| [命題4.2の判定への適用](../paper/main-ja.pdf#page=8) | [`minor_formula`](../PITResponse.lean#L192)、[`hit_minor`](../PITResponse.lean#L208)、[`local_complete`](../PITSearch.lean#L129) | 非零小行列式を保つ変位を得た後、最後の格子で非零の和を検出する。 |
| [第5.1節](../paper/main-ja.pdf#page=9) | [`phase_spec`](../../edmonds-coefficient-rank/Algorithm.lean#L136)、[`basePoint_ok`](../PITSearch.lean#L92) | 各行列束に対してランクを最大にする点を得る。 |
| [第5.2節と命題5.2](../paper/main-ja.pdf#page=10) | [`some_base`](../PITSearch.lean#L103)、[`answer`](../PITSearch.lean#L59)、[`answer_correct`](../PITSearch.lean#L160) | 出発点の線形結合に良い基点が含まれることと、判定値の正しさを示す。 |
| [第6.1節](../paper/main-ja.pdf#page=10) | [`formal_pad`](../PITShape.lean#L79)、[`certPad`](../PITPad.lean#L55)、[`correct`](../PITDeterminant.lean#L160)、[`certDet`](../PITDetCost.lean#L121) | 次数をそろえ、行の置き換えを繰り返して数値行列式を計算する。 |
| [第6.2〜6.3節](../paper/main-ja.pdf#page=12) | [`certCenter`](../PITPrepare.lean#L119)、[`certSearch`](../PITCost.lean#L135)、[`poly_searchCost`](../PITPoly.lean#L80) | 中心の探索、全候補の走査、中間値の高さを追跡し、費用が多項式で抑えられることを示す。 |
| [第6.4節と定理1.1](../paper/main-ja.pdf#page=13) | [`field_correct`](../PITField.lean#L128)、[`rat_correct`](../PITRational.lean#L165)、[`rat_spec`](../PITRational.lean#L106)、[`plan`](../PITPlan.lean#L37) | 体上の実装、有理数上の直接計算、次元に依存する初期計算を一つの主定理にまとめる。 |

## 数式をコードで追うとき

- [`PITSearch.lean`](../PITSearch.lean) の `Config` の `single` と `combined` は、それぞれ $(d,1)$ と $(ds,sd\lfloor\log_2 s\rfloor)$ の探索用データである。`first` と `last` が論文の $L_1,L_2$、`width` が $g$、`depth` が $L_2+\ell$ に当たる。
- 補題2.1の支持サイズは「以下」、探索する集合 $\mathcal S_k(a)$ の支持サイズは「未満」である。最後に探すのは、中心から $L_2+\ell$ 座標**未満**を変えた点である。コードの `Nat.log 2 0` は $0$ となる。
- [`Code.run`](../../edmonds-coefficient-rank/ModelMachine.lean#L196) は、出力、基本操作数、スカラーの高さの最大値を一つの `Outcome` として返す。初期計算と合わせた時間の上界と、[約分に使う整数を含むビット長上界](../../edmonds-coefficient-rank/AlgorithmRational.lean#L147) は同じ実行についての主張である。
- [検証例](../scripts/Examples.lean) は、有限体上での $X^2-X$、空和、同じ項の打ち消し、零次行列式を扱う。特に $\mathbb F_2$ 上で全点の関数値がゼロでも、形式多項式が非零なら出力は $0$ となる。

## 形式化の範囲

主定理は固定した $s,d$ についての恒等性判定である。小行列式は正当性の証明のために選ばれ、実行時にその小行列式を指定する必要はない。付録Aにある有限テスト族の具体的な事前生成手順、補題2.1の直後の最良性の例、系6.1の基底を出力する手順と主小行列式への応用は、論文で別に示した。Lean の主定理は次元と入力の前に有限データの存在を示す。

[検証対象のファイル一覧](lean-sources.sha256) はこの版の両プロジェクトのソースを特定するためのものである。
