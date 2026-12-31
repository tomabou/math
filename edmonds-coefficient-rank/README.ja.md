# 係数ランクの上限を固定すれば Edmonds 問題は決定的多項式時間で解ける

**Kazuki Matoya** · Lean 4.28.0 · mathlib v4.28.0 · ソフトウェア 0.2.0

[Hexagon 2612.09187](https://hexagonmath.org/2612.09187) · [TeX](paper/main.tex) · [保証範囲と改訂履歴](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [14本の比較](https://github.com/tomabou/math/blob/main/hexagon/README.ja.md)

[日本語論文](paper/main-ja.pdf) · [英語論文](paper/main.pdf) · [主定理](Main.lean#L59-L77) · [論文と Lean の対応](docs/Lean-map-ja.md) · [English](README.md)

**各変数の係数行列のランクに固定上限を設ければ、任意の体上で Edmonds 問題を決定的多項式時間で解ける。** 長方形行列の可換ランクを計算する一般形を Lean 4 で形式化し、有理数上ではビット長の多項式上界も証明した。

**最初に読む箇所**　[日本語論文の8〜9ページ](paper/main-ja.pdf#page=8)に、記号、量化の順序、第6〜7節の見取り図をまとめた。三変数の例で、ランクがまだ上がらない移動をなぜ選ぶのかを考える。第7節では、次数を固定する議論と、次数を選び直す議論で、何を比較するかを分けて説明する。[改訂後の英語論文の7〜9ページ](paper/main.pdf#page=7)も同じ例を扱う。どちらの論文も Lean を実行せずに読める。

体 $K$ と、成分が明示された $r \times c$ 行列 $A,B_1,\ldots,B_m$ を考える。各 $\operatorname{rank}_K B_i$ の上限 $d$ を固定すると、

$$
\operatorname{rank}_{K(x_1,\ldots,x_m)}
\left(A+\sum_{i=1}^m x_i B_i\right)
$$

を決定的に多項式時間で求められる。定数項 $A$ のランク、行数、列数、変数の個数、求めるランクは自由に大きくできる。[答え自体に固定上界がある場合](Examples.lean#L117)もこの定理から従う。

## 係数ランクと計算量

$N=r+c+m$ とする。実行時間は固定した $d$ ごとに $N$ の多項式で抑えられる。テストが参照するブロック数と一度に動かす座標数を通じて、その次数は $d$ に依存し得る。[英語論文の第11節](paper/main.pdf#page=30)では、各段階でランクを上げられるかどうかの判定には高々 $1+(md)^2$ 個の候補で足りることを示し、その候補を効率よく選ぶ問題を述べる。この考察は Lean の主定理の範囲外である。

## どこまで形式化したか

[`BoundedRank.fixed_coefficient_rank`](Main.lean#L59) は、$d$ を固定した後、体や入力を知る前に有限のテスト族、探索の支持の上限、時間とビット長を抑える多項式、準備計算と本体のプログラムを選ぶ。変数の個数を Lean では `n` と書く。

- 任意の体で、準備計算を含めて $T_d(N)$ ステップ以内に停止する。有限体にも対応するため、$K(t)$ の演算を $K$ の演算と配列操作で実現した。
- 有理数の算術版は入力のビット長を知らずに実行する。入力の各成分が既約表示で $H$ ビット以内なら、同じ実行の中間値、約分前の分子・分母、互除法の途中の値のビット長を $P_d(N+H)$ で抑えられる。
- [二進版](BinaryRank.lean#L76) は各成分を符号 1 ビット、分子の絶対値と正の分母を表す各 $H$ ビットの桁列で受け取る。計 $2H+1$ ビットのこの入力から、作業用の桁の追加を含めて $P_d(N+H)$ ステップ以内に同じ答えを返す。分数の演算は個々のビットの操作に分解した。添字演算と配列の単一要素へのアクセスは引き続き単位コストとする。[実際の入力の最大ビット長を使う系](Examples.lean#L162)もある。

[共通中心定理](paper/main.pdf#page=6)で変更する座標数は、選んだ中心から数えて $L(d)$ 未満である。各段階の出発点から中心に移るまでの変更はこの数に含めない。係数ランクの仮定は、返り値が可換ランクと一致することに使う。停止性と時間上界はこの仮定を外しても成立する。

## 検証方法

Git と [elan](https://github.com/leanprover/elan) を用意し、`tomabou/math` のルートで次を実行する。初回は依存ライブラリの取得にネットワークを使う。

```sh
cd edmonds-coefficient-rank
bash scripts/verify.sh --cache
```

ビルド、公理の監査、全モジュールのカーネル再検査を順に行う。`--fresh` を追加すると、主定理とそのインポート先を空の環境から再検査する。依存関係は [lake-manifest.json](lake-manifest.json) で固定した。手順と検査範囲は [検証記録](docs/Verification.md) にまとめた。

## 論文と解説

| 読みたい内容 | 資料 |
| --- | --- |
| 英語第2版の日本語訳と証明 | [PDF 全33ページ](paper/main-ja.pdf) ・ [LuaLaTeX 原稿](paper/main-ja.tex) |
| 英語論文 | [PDF 全32ページ](paper/main.pdf) ・ [pdfLaTeX 原稿](paper/main.tex) |
| 日英のページ対照と宣言の対応 | [論文と Lean の対応](docs/Lean-map-ja.md) |
| GitHub 上で読める日本語の解説 | [日本語の証明](docs/Proof-ja.md)。この解説の第5〜6節が論文の第6〜7節に対応する。 |
| 証明と実行モデルの確認 | [数学の解説](docs/Mathematics.md) ・ [計算量の解説](docs/Computation.md) ・ [追加例の Lean 証明](ReadingExamples.lean) |

Lean パッケージの変更は[改訂履歴](CHANGELOG.md)にまとめた。主定理と従来の94個の Lean モジュールは[初版の形式化](https://github.com/tomabou/math/tree/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank)から変更していない。追加例の22件の定理を含め、上の手順で検証できる。各入力について反復回数を決める準備も時間上界に含まれる。一方、有限の検査族を得る存在証明は古典的であり、係数ランクの上限を入力の一部とした場合の多項式時間性や、実用的な求解ソフトの提供は対象外である。

## 出典と版

Kazuki Matoya, [*A Deterministic Polynomial-Time Algorithm for Edmonds’ Problem with Bounded Coefficient Rank*](https://hexagonmath.org/2612.09187), Hexagon 2612.09187. [Hexagon 第2版](https://hexagonmath.org/2612.09187v2)（[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)）の英語本文に、関連研究との比較と検証手順を追記した。[日本語訳](paper/main-ja.pdf)は英語第2版に対応する。Lean のパッケージの版は [CITATION.cff](CITATION.cff) に記した。Lean での証明、原稿の作成と改訂、参考文献の確認、和訳、追加例の形式化に OpenAI Codex を使用した。
