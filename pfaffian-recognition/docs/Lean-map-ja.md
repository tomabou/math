# 論文と Lean の対応

[英語版](../paper/main.pdf) · [日本語版](../paper/main-ja.pdf) · [証明の要点](Proof-ja.md) · [検証手順](Verification.md)

英語版と日本語版は式番号とページが共通である。Lean では `Pfaffian` 名前空間を使う。計算量の補題は主に `Pfaffian.Cost`、命令木に関する補題は `Pfaffian.Template` にある。

## 定理 1 の読み方

[`pfaffian_recognition_in_p`](../PfaffianRecognition/Main.lean#L120) の量化順序は次の通りである。

1. 有限テストを含む計画 `t`、初期化手続き `e`、判定用と構成用の固定のひな型 `dec` と `build`、共通の多項式 `T` が存在する。
2. すべての頂点数 $n$ と辺数 $m$ について、[`RunsIn`](../PfaffianRecognition/Main.lean#L89) が両プログラムの生成結果と費用を保証する。
3. すべての [辺リスト `G`](../PfaffianRecognition/Graph.lean#L20) について、判定結果が真であることと [`Yes G`](../PfaffianRecognition/Answer.lean#L46) が同値であり、構成結果は [`Spec G`](../PfaffianRecognition/Answer.lean#L48) を満たす。後者は成功と存在の同値に加えて、出力した向きそのものの正しさを要求する。

## 1ページ　符号

| 論文の内容 | 対応する定義と証明 |
| --- | --- |
| 有限単純グラフの符号化 | [`Simple`](../PfaffianRecognition/Graph.lean#L30) · [`all_graphs`](../PfaffianRecognition/Matching.lean#L22) · [`checkList_iff`](../PfaffianRecognition/Answer.lean#L24) |
| 頂点を相手に送る対合と mathlib の完全マッチングの全単射 | [`Perfect`](../PfaffianRecognition/Graph.lean#L40) · [`matchingEquiv`](../PfaffianRecognition/Matching.lean#L80) |
| 端点列の置換、転倒数、向きの係数 | [`matchingPerm`](../PfaffianRecognition/Sign.lean#L106) · [`inversions_eq`](../PfaffianRecognition/Sign.lean#L183) · [`termSign_eq`](../PfaffianRecognition/Sign.lean#L206) |
| 式 (1) と $\lambda=1$ の同値性 | [`residual_eq`](../PfaffianRecognition/Graph.lean#L177) · [`orientation_iff`](../PfaffianRecognition/Graph.lean#L191) · [`pfaffian_iff_signs`](../PfaffianRecognition/Sign.lean#L218) |

[`Ix m`](../PfaffianRecognition/Graph.lean#L23) の `none` が $\lambda$、`some none` が $s$、`some (some e)` が $b_e$ である。方向ビット `true` は小さい端点に向かう。

## 2ページ　行列式と平方公式

| 論文の内容 | 対応する定義と証明 |
| --- | --- |
| 式 (2) のマッチング展開 | [`det_tutte`](../PfaffianRecognition/Tutte.lean#L124) · [`weight_square`](../PfaffianRecognition/Paper.lean#L20) · [`matching_expansions`](../PfaffianRecognition/Paper.lean#L43) |
| 完全マッチングの指示ベクトルでの値 | [`det_mask`](../PfaffianRecognition/Tutte.lean#L154) · [`bad_mask`](../PfaffianRecognition/Marks.lean#L126) |
| 式 (3) の全点で有効な削除差分 | [`bad`](../PfaffianRecognition/Marks.lean#L95) · [`bad_eq`](../PfaffianRecognition/Marks.lean#L116) |
| 式 (4) と $P_u=DQ_u^2$ | [`inv_diag`](../PfaffianRecognition/Factors.lean#L110) · [`four_det`](../PfaffianRecognition/Update.lean#L35) · [`bad_formula`](../PfaffianRecognition/Update.lean#L121) |
| ブロック幅と正則性 | [`blocks_mul`](../PfaffianRecognition/Factors.lean#L68) · [`reg_iff`](../PfaffianRecognition/Response.lean#L30) |
| 式 (5) で重みを吸収 | [`lifted_response`](../PfaffianRecognition/Response.lean#L47) · [`lifted_entry`](../PfaffianRecognition/Response.lean#L63) |
| 応答行列に関して全次数 2 以下 | [`fits_lifted`](../PfaffianRecognition/Response.lean#L70) · [`fits_objective`](../PfaffianRecognition/Response.lean#L94) · [`bad_response`](../PfaffianRecognition/Response.lean#L123) |

式 (4) の論文中の証明では相補小行列を使う。Lean では二辺の削除を4列の更新で実装し、小さい行列式を直接計算した。

## 3ページ　共通中心と構成

| 論文の内容 | 対応する定義と証明 |
| --- | --- |
| 基点と二つの予算 | [`plan_exists`](../PfaffianRecognition/Search.lean#L25) · [`base_regular`](../PfaffianRecognition/Search.lean#L70) |
| 式 (6) に使う既存定理 | [`cover_exists`](../../edmonds-coefficient-rank/BDReduction.lean#L125) · [`WS.saturate_ok`](../../edmonds-coefficient-rank/WSJourney.lean#L81) · [`Journey.hits`](../../edmonds-coefficient-rank/BDSearch.lean#L79) |
| 補題 2 と指定された向きの検査 | [`mask_hit`](../PfaffianRecognition/Search.lean#L84) · [`center_complete`](../PfaffianRecognition/Search.lean#L95) · [`prescribed_iff`](../PfaffianRecognition/Paper.lean#L55) |
| 削除・強制の分割と違反行の抽出 | [`partition`](../PfaffianRecognition/Extract.lean#L57) · [`shrink_progress`](../PfaffianRecognition/Extract.lean#L84) · [`isolate_ok`](../PfaffianRecognition/Extract.lean#L142) |
| 式 (7) が解を固定し、非零列を減らすこと | [`correct_eq`](../PfaffianRecognition/Elimination.lean#L60) · [`keeps_eliminate`](../PfaffianRecognition/Elimination.lean#L113) · [`pass_progress`](../PfaffianRecognition/Elimination.lean#L136) |
| 射影と出力 | [`Projection.iff_fixed`](../PfaffianRecognition/Elimination.lean#L50) · [`system_projection`](../PfaffianRecognition/Recognition.lean#L63) · [`answer_correct`](../PfaffianRecognition/Answer.lean#L56) |

`center_complete` は完全マッチングの存在も基点の正則性も仮定しない。違反行を仮定したときに限り、その行に対応するマッチングから基点の正則性を導出する。

## 4ページ　プログラムと計算量

| 段階 | 対応する定義と証明 |
| --- | --- |
| 制御、行列式、削除差分 | [`certCheckList`](../PfaffianRecognition/ControlCost.lean#L78) · [`certDet`](../PfaffianRecognition/DataCost.lean#L121) · [`certTest`](../PfaffianRecognition/MarkCost.lean#L171) |
| 探索、抽出、消去、出力 | [`certSearch`](../PfaffianRecognition/SearchCost.lean#L117) · [`certIsolate`](../PfaffianRecognition/ExtractCost.lean#L117) · [`certReduce`](../PfaffianRecognition/EliminationCost.lean#L125) · [`certAnswer`](../PfaffianRecognition/OutputCost.lean#L49) |
| 格子の準備と二元体への変換 | [`prepare_ok`](../PfaffianRecognition/Program.lean#L36) · [`Scalar.backend`](../../edmonds-coefficient-rank/SCBackend.lean#L62) · [`program_correct`](../PfaffianRecognition/Program.lean#L91) |
| 多項式、カウンタ、初期化 | [`poly_answer`](../PfaffianRecognition/Polynomial.lean#L131) · [`program_indices`](../PfaffianRecognition/Program.lean#L110) · [`poly_program`](../PfaffianRecognition/Program.lean#L123) · [`initialization`](../PfaffianRecognition/Initialization.lean#L36) |
| 一様な命令木の生成 | [`erase`](../PfaffianRecognition/UniformSyntax.lean#L36) · [`Recipe.run`](../PfaffianRecognition/UniformSyntax.lean#L76) · [`fixed_program`](../PfaffianRecognition/UniformProgram.lean#L65) · [`decision_recipe`](../PfaffianRecognition/Main.lean#L112) |

[検証手順](Verification.md) に、計算モデル、有限テストの選び方、テープ機械による模倣との境界を記した。[例題](../scripts/Examples.lean) には論文の $K_{3,3}$ と $K_4$ の計算がある。
