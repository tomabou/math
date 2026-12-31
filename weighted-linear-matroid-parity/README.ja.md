# 重み付き線形マトロイドパリティ

**Kazuki Matoya** · [English](README.md) · [日本語論文](paper/main-ja.pdf) · [英語論文](paper/main.pdf) · [検証手順](docs/VERIFICATION.ja.md)

行フルランクの $m$ 行 $n$ 列の行列を考える。列は二本ずつペアに分かれ、各ペアに重みが付いている。ペアを丸ごと選んで基底を作る方法のうち重みの総和が最小のものを求める。基底を作れない場合は解なしと判定する。$n$ は列数で、ペアは $n/2$ 個ある。

任意に固定した $\varepsilon>0$ に対して、$m>0$ のときの決定性アルゴリズムの計算量は

$$
O_{\varepsilon}\!\left(mn^{5/2+\varepsilon}\right)
$$

となる。

| モデル | 仮定 | Lean の入口 |
|---|---|---|
| 算術 RAM | 行列は等号判定のできる任意の体上。価格は正の単位と正確な二等分を備えた全順序可換群の元。 | [PortEpochWeightedParityMain](Lean/PortEpochWeightedParityMain.lean) |
| ワード RAM | 固定有限体上で、整数重みの絶対値は固定した $d$ に対して $(n+2)^d$ 以下。定数は体と $d$ にも依存する。 | [WordCPUMain](word-ram/Lean/WordCPUMain.lean) |

ワード RAM 版は行数が零の場合も扱い、空集合を返す。算術 RAM 版で数えるのは正確な演算の回数であり、有理数のビット計算量までは評価していない。

## 論文の読み方

[日本語版の全文](paper/main-ja.pdf)は Lean の知識を前提にせず、通常の数学の記法で証明をたどれる。英語版と定理・式・図の番号をそろえた。

* **第1–2節**では関連研究と計算量の比較に続き、最も安いペアを一度選んでから外す例を追う。アルゴリズムの流れと、更新を $\sqrt n$ 程度ずつまとめる理由は、この部分だけでも分かる。
* **第3–7節**では行列式と奇数カットから最適性を証明する。探索と縮約、展開と接触が重なるときの成分の相殺、入れ子になった花の通過経路を増大後に組み直す方法を扱う。
* **第8–9節**では行列成分の参照回数を評価し、同じ変換元を使う更新をまとめ、短いワードで同点を正確に判定する。
* **第10節**では、基底に限らず重み最大の独立なペア集合を求める場合への帰着と、形式証明が保証する範囲を述べる。

[日本語 TeX](paper/main-ja.tex) · [英語 TeX](paper/main.tex) · [PDF の作成方法](paper/README.md)

## 証明と計算例の確認

二つの Lake プロジェクトは独立にビルドする。それぞれ、指定された機械の一つの実行について答えの正しさと命令数の上界を証明する。論文の増大操作では子から親へ順にピボットを行い、形式化ではブロックを使って処理する。両者の関係と相違点は[対応表](docs/LEAN-MAP.md)を参照されたい。

| 目的 | 資料 |
|---|---|
| ソースの照合、ビルド、主定理の再検査 | [日本語の検証手順](docs/VERIFICATION.ja.md) · [英語版](docs/VERIFICATION.md) |
| 算術 RAM 版の実装を追う | [証明の見取り図](PROOF-OVERVIEW.ja.md) · [技術ノート](docs/TECHNICAL-NOTE.md) |
| ワード RAM 版の実装を追う | [証明の見取り図](word-ram/PROOF-OVERVIEW.ja.md) · [技術ノート](word-ram/docs/TECHNICAL-NOTE.md) |
| 本文の例を実行し、小さな入力を全列挙で検算する | [Python の参照実装](reference/README.md) |

参照実装は素体上で計算し、行列を直接走査する。小規模な例で証明の手順を確認するためのコードであり、高速化した版の計算量は論文と機械の定理で扱う。

## 出典と引用

Lean ソースは `tomabou/weighted-linear-matroid-parity` のコミット `0c5c9c4c16132c5a461b80d050204c52478350e8` のものを保持している。両方のプロジェクトで Lean と Mathlib の版を固定した。同梱した行列積に関する依存部分には、[出典](LICENSES/OAI-ORIGIN)に示した [Apache 2.0 ライセンス](LICENSES/OAI-Apache-2.0.txt)が適用される。

論文の引用には Kazuki Matoya, *A deterministic $O_\varepsilon(mn^{5/2+\varepsilon})$ algorithm for weighted linear matroid parity* を使用できる。[引用情報](CITATION.cff)も収録した。形式証明の特定の版を参照する場合は、リビジョンと対応表の定理名を併記されたい。

算術 RAM 版のアルゴリズムと形式証明の開発には AI による支援を用いた。今回の数学的な論証の記述、日英の原稿、計算例の確認には OpenAI Codex を用いた。
