# Weighted Linear Delta-Matroid Intersection in Deterministic $O_\varepsilon(N^{5/2+\varepsilon}\log(2+W))$ Time

[英語論文](paper/main.pdf) · [LaTeX ソース](paper/main.tex) · [要旨](paper/abstract.txt) · [論文と証明の対応](paper/README.md)

**Kazuki Matoya** · Lean 4.28.0 · [English](README.md) · [日本語の証明案内](docs/README.ja.md) · [検証記録](VERIFICATION.md)

同じ体上の二つの射影線形デルタマトロイドに対し、両方で実行可能な集合のうち、重みの総和が最大になるものを求めます。左右で異なる私有要素を補うことができ、解があればその二つの補完も返します。解が存在しない場合はそのことを報告します。

## 先行研究との関係

[先行論文（Hexagon 2612.04675）](https://hexagonmath.org/2612.04675)では、順序体の重みに対して $O(N^5)$ 回の基本操作で解きました。今回は絶対値が $W$ 以下の符号付き整数重みを扱い、重みを上位の桁から順に処理します。共有要素と左右の私有要素の総数に 1 を加えたものを $N$ とすると、任意に固定した $\varepsilon>0$ に対する決定的アルゴリズムの計算量は

$$
O_\varepsilon(N^{5/2+\varepsilon}\log(2+W))
$$

です。体演算と零判定、重みや双対変数の算術演算と比較、添字演算、配列の一要素の読み書きを単位コストとします。

## 主定理と検証

[主定理](FastLDMI/Main.lean#L54)は全入力に対するプログラムの存在、停止性、解の正しさ、同じ実行に対する計算量上界をまとめて示します。[系](FastLDMI/Statement.lean)では行列式を使った条件を確認できます。

このディレクトリで、証明に使うファイルのハッシュだけを照合するには次を実行します。

~~~sh
bash scripts/check.sh --sources
~~~

依存関係の取得、ビルドとカーネル再検証には Git、Bash、Elan を使います。初回は数時間かかる場合があります。

~~~sh
bash scripts/check.sh --cache --fresh
~~~

第26版の[検証ログ](checks/verify26.log)と[検証手順](VERIFICATION.md)を同梱しています。論文には自然言語による証明を収録しました。アルゴリズムと証明の検討、原稿の作成、Lean による形式化と検証に OpenAI Codex を使用しました。
