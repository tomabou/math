# Hexagon 掲載情報と改訂稿の確認手順

[改訂稿 PDF](../paper/main.pdf) ・ [原稿](../paper/main.tex) ・ [要旨](../paper/abstract.txt) ・ [Lean 検証記録](../VERIFICATION.md) ・ [Hexagon 公式案内](https://hexagonmath.org/about)

## 掲載版と改訂稿

*Fast Witness Recovery for Weighted Linear Delta-Matroid Intersection*（Kazuki Matoya）の初版は [Hexagon 2612.09200v1](https://hexagonmath.org/2612.09200v1) です。このリポジトリの英語論文は初版をもとに2026年12月31日に作成した改訂稿です。掲載された各版と公開日は [Hexagon の版履歴](https://hexagonmath.org/2612.09200) で確認できます。

第11節から [公開リポジトリ](https://github.com/tomabou/deltamatroid-intersection) と証明に使ったコミット [`9b5e57bc60f2`](https://github.com/tomabou/deltamatroid-intersection/tree/9b5e57bc60f285f3674bad76a0fd12a35676eee5) に移動できます。証明の入力は [PROOF-SHA256SUMS](../PROOF-SHA256SUMS) で特定できます。[検証記録](../VERIFICATION.md) の日付は2026年12月26日です。

## 比較と検証の範囲

- **先行研究との比較**　[Koana–Wahlström, STACS 2025](https://doi.org/10.4230/LIPIcs.STACS.2025.62) の p. 62:8、Corollary 4、Theorem 5、Corollary 6 と、本稿の表1を照合します。任意の解・最適値・最適解の区別、体のサイズの条件、演算モデルの違いが重要です。
- **同著者の別稿**　[算術モデルで決定的な強多項式時間を達成する論文](https://hexagonmath.org/2612.04675v2)とは、対象となる表現、重み、乱択、計算量の依存先が異なります。今回は小さな平均絶対重みでの高速な解の復元に焦点を当てています。
- **定理の範囲**　第1節の主定理、第6節の非一様な計算モデル、第10節の有限のしきい値、第11節の Lean 宣言名を確認します。射影付きでは両方の補助次元を数えます。

第11節には、数学的議論の展開、Lean による形式化、検証の実行、原稿の執筆、先行研究との比較と読書案内の改訂に OpenAI Codex を使用したことを記載しています。Lean が検査するのは定義された計算モデル上の形式的な命題です。文献の解釈や自然言語による説明との対応は別途確認する必要があります。

## 原稿と証明資料

[書誌情報](../CITATION.cff) と[要旨](../paper/abstract.txt)を改訂稿と照合します。論文とリポジトリ内の資料は、それぞれの配布条件を確認してください。

投稿用の `dist/hexagon-source.zip` は直下に `main.tex` だけを収めます。図は TikZ、参考文献は本文中の `thebibliography` を使っています。Lean のソース、[三角形の実験](../examples/triangle.html)、[和文解説](guide-ja.pdf)、PDF やビルドログは ZIP に含めません。

## 手元での確認

リポジトリのルートで `python3 scripts/check-source.py` を実行すると証明の入力を確認できます。Lean のビルドと検証には[検証手順](../VERIFICATION.md)を参照してください。

英語論文の再生成には Python 3.10 以降と pdfLaTeX を使います。

```sh
python3 scripts/build-paper.py
unzip -l dist/hexagon-source.zip
```

スクリプトは ZIP 内のファイルを空のディレクトリに取り出し、シェル実行を無効にして3回組版します。`dist/deltamatroid-intersection.pdf` が確認用 PDF です。原稿を変更して追跡対象の PDF も更新するときは `--update`、同一 TeX 環境で既存の PDF とバイト単位で照合するときは `--compare` を使います。要旨や書誌情報を修正した場合は [要旨テキスト](../paper/abstract.txt) と [CITATION.cff](../CITATION.cff) も確認してください。

和文解説は XeLaTeX、Noto Serif CJK JP、Noto Sans CJK JP、Latin Modern Mono を使います。次の操作は任意です。

```sh
mkdir -p build/guide
xelatex -no-shell-escape -halt-on-error -output-directory=build/guide docs/guide-ja.tex
xelatex -no-shell-escape -halt-on-error -output-directory=build/guide docs/guide-ja.tex
```

最後に Hexagon 上で生成されたプレビューをローカル PDF と照合します。表1、図2・3、主定理の式、参考文献のリンクを重点的に確認してください。
