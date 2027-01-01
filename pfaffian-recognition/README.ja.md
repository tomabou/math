# Pfaffian 向きを多項式時間で求める

*Finding Pfaffian Orientations in Polynomial Time*

**Kazuki Matoya** · [Hexagon 2701.00570](https://hexagonmath.org/2701.00570) · 2027年1月1日プレプリント · Lean 4.28.0 · mathlib v4.28.0

Hexagon 初版の題名は「Pfaffian Recognition is in P」です。

[日本語論文・4ページ](paper/main-ja.pdf) · [日本語 TeX](paper/main-ja.tex) · [英語論文・4ページ](paper/main.pdf) · [英語 TeX](paper/main.tex) · [English README](README.md)

[主定理](PfaffianRecognition/Main.lean#L120) · [証明の要点](docs/Proof-ja.md) · [論文と Lean の対応](docs/Lean-map-ja.md) · [検証手順](docs/Verification.md) · [例題](scripts/Examples.lean) · [書誌情報](paper/RECORD.md)

**有限単純グラフが与えられたとき、決定的多項式時間で Pfaffian 向きを構成するか、存在しないと正しく判定できる。** Pfaffian 向きとは、Pfaffian 展開で完全マッチングに対応する項の符号がすべて一致する向きである。その向きが分かると、行列式を使って完全マッチングの個数を求められる。

[Kasteleyn（1963）](https://doi.org/10.1063/1.1703953) は、平面格子上の完全マッチングを Pfaffian で数える方法を示した。[Little（1973）の系2](https://doi.org/10.4153/CJM-1973-077-1) は、Pfaffian 向きが存在しないことを完全マッチングの族の偶奇で特徴付ける。[論文の第1節](paper/main-ja.pdf#page=1) では $K_{3,3}$ の六本の式を例に取り、[証明の要点](docs/Proof-ja.md) で系2との対応を説明した。

## 証明の要点

完全マッチング $M$ ごとに、交差数の偶奇と辺の向きから二元体上の方程式を作る。変数は辺の向き $b$、共通の符号 $s$、交差項の係数 $\lambda$ である。

$$
r_M(\lambda,s,b)=\lambda\,\operatorname{cr}(M)+s+\sum_{e\in M} b_e=0.
$$

$\lambda=1$ の解が求める向きを与える。式が指数個あっても、候補の検査には共通の多項式個の評価点を使える。

1. [Pant–Singh の平方公式](https://arxiv.org/pdf/2610.29817v2#page=9)で、違反の検出多項式を正則点において行列式と平方の積に分解する。
2. [論文の式 (5)](paper/main-ja.pdf#page=2) で辺の重み全体を逆行列の列に吸収する。平方の中身はブロック幅 2 の一つの応答行列について [2 次以下](PfaffianRecognition/Response.lean#L94) になる。
3. [共通中心定理](https://hexagonmath.org/pdf/2612.09187v3#page=6)を使って [全候補に共通の検査](PfaffianRecognition/Search.lean#L95) を作る。検査に失敗したら辺の削除と強制で、違反する完全マッチングを一つ復元する。
4. 単位行列から始め、得られた式を使って列を一斉に更新する。更新ごとに非零列が少なくとも一本減る。辺数を $m$ とすると、高々 $m+2$ 回で [解空間への射影](PfaffianRecognition/Recognition.lean#L63) が得られる。

## 再検証

[tomabou/math](https://github.com/tomabou/math) で `edmonds-coefficient-rank`、`determinant-sum-pit` と同じ階層にこのフォルダを置く。[elan](https://github.com/leanprover/elan)、Git、Bash を用意し、リポジトリのルートで次を実行する。

~~~sh
cd pfaffian-recognition
bash scripts/verify.sh --cache
~~~

通常のビルドは `lake build` で行える。上のスクリプトはさらに、公理の監査、例題の検証、プロジェクト内の証明の再検査を行う。`--fresh` を加えると、依存先を含めて空のカーネル環境から再検査する。

## 形式化の範囲

- [入力](PfaffianRecognition/Graph.lean) は明示した頂点集合と辺の列で、各辺は小さい端点を先に書く。辺の列の順序は任意である。ループ、端点の逆順、重複は不正な入力として拒否する。[mathlib の完全マッチングとの全単射](PfaffianRecognition/Matching.lean#L80) と、[置換の符号と交差数の関係](PfaffianRecognition/Sign.lean#L206) も証明した。
- [主定理](PfaffianRecognition/Main.lean#L120) は入力サイズを受け取る前に、有限テスト、初期化プログラム、判定用と構成用の命令木のひな型、共通の多項式を固定する。二元体上のプログラムについて、[一様な生成](PfaffianRecognition/UniformProgram.lean#L65)、初期化、実行、コードサイズ、カウンタのビット長を検証した。
- Lean ではリポジトリの [閉じたプログラムの計算モデル](../edmonds-coefficient-rank/ModelMachine.lean#L151) を使う。チューリング機械での模倣は論文の第4節で説明する。テスト族は存在証明から選ぶため、具体的なテスト表や実用向けの実行ファイルは含まない。

[例題](scripts/Examples.lean) では $K_4$ の向き、行列式が消えても違反が見つかる特異点、$K_{3,3}$ の六本の式による矛盾、辺がないグラフ、不正な入力を検証する。
