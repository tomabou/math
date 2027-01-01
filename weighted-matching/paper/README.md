# A Strongly Polynomial Las Vegas Algorithm for Weighted Matching in General Graphs

一般グラフの重み付きマッチングに対する強多項式時間ラスベガス型アルゴリズム

**Kazuki Matoya** · [English PDF](main.pdf) · [日本語 PDF](main-ja.pdf) · [Hexagon 2612.09194](https://hexagonmath.org/2612.09194) · [BibTeX](citation.bib)

## Reading guide

Sections 1–2 compare the bounds for real and integer weights and explain the role of odd sets. Section 3 states Theorem 1 (`GM.main`) and specifies the unit-cost arithmetic and comparison model. Sections 4–8 prove correctness, termination and the separate expected and worst-case operation bounds. Section 9 bounds the bit lengths of the numbers in the rational arithmetic trace. A bit-operation count and the cost of a floating-point implementation lie outside these bounds.

Appendices A and B cover transportation and augmenting search. Appendix C identifies the Lean declarations, the verification scripts and the use of AI in preparing the paper. See the [proof map](../docs/proof-map.md) and the [proof sources at c3d168765d78](https://github.com/tomabou/math/tree/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-matching).

## 読み方

第 1〜2 節では実数重みと整数重みでの計算量を比較し、奇集合の役割を説明します。第 3 節に定理 1（`GM.main`）と単位コスト算術・比較モデルの定義があります。第 4〜8 節で正当性と停止性を証明し、期待操作数と最悪時の操作数を別々に評価します。第 9 節のビット長の上界は、有理数入力の算術記録に現れる数値を対象とします。ビット演算の回数と浮動小数点実装の実行時間は評価の対象外です。

付録 A は輸送、付録 B は増加路探索を扱います。付録 C に Lean の宣言との対応、検証手順と原稿作成時の AI 利用を記載しています。[本文と証明の対応表](../docs/proof-map.md)と[検証用ソースの固定版](https://github.com/tomabou/math/tree/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-matching)も参照できます。

## Source files and PDF builds / ソースと組版

[main.tex](main.tex) and [main-ja.tex](main-ja.tex) select [English](en/) and [Japanese](ja/) text. Both editions share [layout.tex](layout.tex), [article.tex](article.tex), the [TikZ figures](figures/) and the [bibliography](references.tex). The separate [citation.bib](citation.bib) is for citing this paper.

英語版と日本語版は節、定理、数式の番号、図表と参考文献を共有しています。英語版は pdfLaTeX、日本語版は XeLaTeX と xeCJK で組版します。両版とも TeX Live、Latin Modern、TikZ、latexmk、GNU Make を使い、日本語版では Noto Serif CJK JP、Noto Sans CJK JP、Noto Sans Mono CJK JP も使います。

For Debian, the following packages cover the TeX engines, xeCJK, fonts and build tools.

```bash
sudo apt-get install make latexmk texlive-latex-base texlive-xetex texlive-latex-extra \
    texlive-pictures texlive-lang-cjk texlive-lang-chinese texlive-lang-japanese \
    fonts-lmodern lmodern fonts-noto-cjk
```

Run the desired command from the project directory. プロジェクトのディレクトリから、必要な版のコマンドを実行します。

```bash
make -B -C paper english
make -B -C paper japanese
```

The output files are `paper/main.pdf` and `paper/main-ja.pdf`. Build intermediates stay in `paper/build/`. PDF builds are independent of Lean. Follow the [project instructions](../README.md) to check the formal theorem.

PDF の生成と Lean の検証は独立した作業です。形式化した定理の検証については[プロジェクトの手順](../README.md)を参照してください。
