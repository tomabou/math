# A Strongly Polynomial Las Vegas Algorithm for Weighted Matching in General Graphs

**Astra 6.3** · [English PDF](main.pdf) · [日本語 PDF](main-ja.pdf) · [BibTeX](citation.bib) · [Paper to Lean](../docs/proof-map.md)

## 論文の構成

1. 第 1 節（1〜4 ページ）では実数重みに対する Gabow 法と整数スケーリング法を比較し、強多項式性の二つの条件と期待操作数の改善を説明します。無向郵便配達問題や三角形の例を通じて、実数重みと奇集合の役割も扱います。
2. 第 2 節（5〜7 ページ）はアルゴリズムの概要と着想です。図 2 は処理の全体像、図 3 は未被覆の自由度、表 2 は一括更新の合格と棄却の例です。印の収支から平方根で探索に切り替える理由を導きます。
3. 第 3 節では主定理、単位コスト算術・比較モデル、入力の帰着、全体の疑似コードを示します。
4. 第 4〜7 節で奇集合の森、価格更新、印による進捗、局所的な乱択の順に証明し、第 8 節で全経路の上界と期待上界を導きます。
5. 第 9 節（23〜25 ページ）は有理数入力での強多項式性の証明です。算術記録の例、表 3 のランクの上界、次数 19 と 21 の導出、二つの解の長さの順に説明します。対象は数値のビット長で、ビット演算時間の評価は含みません。
6. 付録 A は輸送、付録 B は増加路探索、付録 C は Lean との対応と検査手順です。

両版は同じ節・定理・数式番号と参考文献を使います。本文は [ja/](ja/) と [en/](en/)、図は [figures/](figures/)、参考文献は [references.tex](references.tex) にあります。

## PDF を再生成する

両版とも LaTeX の article クラスを使った 11 pt の 1 段組です。英語版は pdfLaTeX、日本語版は XeLaTeX で組版します。ビルドには latexmk と GNU Make も使います。TeX Live と Linux の場合、両版に必要なパッケージを以下のように導入できます。

```bash
sudo apt-get install make latexmk texlive-latex-base texlive-xetex texlive-latex-extra \
    texlive-pictures texlive-lang-cjk texlive-lang-chinese texlive-lang-japanese \
    fonts-lmodern lmodern fonts-noto-cjk
```

リポジトリのルートで `make -B -C paper` を実行します。日本語のみなら末尾に `japanese`、英語のみなら `english` を付けます。`-B` は同梱の PDF があってもビルドを呼び出します。生成物は `paper/main-ja.pdf` と `paper/main.pdf` です。中間ファイルは `paper/build/` に置きます。

## Rebuilding the paper

Start with the motivation and prior bounds on pages 1–4, then the algorithm overview and examples on pages 5–7. The formal statement begins on page 8. Section 9 on pages 23–25 gives a worked example of the arithmetic trace, the rank bounds for intermediate values and the encoding-length proof for both outputs. Both editions share the figures, reference list and numbering. The two root files are [main.tex](main.tex) and [main-ja.tex](main-ja.tex). They load [layout.tex](layout.tex) and [article.tex](article.tex). Each figure is drawn in TikZ. The bibliography is included directly in the sources. The separate [citation.bib](citation.bib) gives the citation for **this** manuscript.

Both editions use the 11 pt LaTeX article class with one column and monochrome figures. The English edition builds with pdfLaTeX. Use a recent TeX Live with latexmk, Latin Modern, TikZ and the LaTeX extras. The Japanese edition builds with XeLaTeX and also requires xeCJK, Noto Serif CJK JP, Noto Sans CJK JP and Noto Sans Mono CJK JP. The Debian package example above covers both editions. Run these commands from the repository root.

```bash
make -B -C paper english
make -B -C paper japanese
```

For the standalone paper archive, run `make -B` in the directory containing the Makefile. The PDF builds are independent of Lean. Follow the [project instructions](../README.md) to check the formal theorem.
