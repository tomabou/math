# 各変数の係数行列のランクが 2 以下の場合の Edmonds 問題に対する決定的アルゴリズム

[全論文の一覧](../README.ja.md) · `edmonds-2r/` で以下のコマンドを実行します。

**Kazuki Matoya** · `tomabou/math/edmonds-2r` · [論文 PDF](paper/main.pdf) · [英語版 v2](https://hexagonmath.org/2612.09001v2) の[冒頭6ページの日本語訳](paper/intro-ja.md) · [Lean 主定理](lean/Edmonds.lean) · [LaTeX ソース](paper/main.tex) · [引用情報](CITATION.cff) · [English](README.md)

[Hexagon 2612.09001](https://hexagonmath.org/2612.09001) · [保証範囲と改訂履歴](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [全16本の比較](../hexagon/README.ja.md)

独立な可換変数を含む行列

$$
A(x)=A_0+\sum_{i=1}^{m}x_i A_i,\qquad
A_i\in\mathbb F^{n\times p},\qquad
\operatorname{rank} A_i\le 2\quad(1\le i\le m)
$$

について、有理関数体 $\mathbb F(x_1,\ldots,x_m)$ 上のランクを決定的に求めます。定数行列 $A_0$ のランクは任意です。長方形行列や非対称行列にも適用でき、各係数行列の行空間や列空間は自由に重なってかまいません。正方行列では、ランクが行列の次数に等しいかを調べることで、行列式が非零多項式かどうかを判定できます。

## Lean で証明したこと

主定理は [`SymbolicRank.edmonds_rank_two`](lean/Edmonds.lean) です。次元・体・入力が決まる前に、[実行可能な3通りのプログラム](lean/RPrograms.lean) を固定します。行列への仮定は各 $A_1,\ldots,A_m$ のランクが高々2であることだけです。行数や列数が 0 の場合と、変数がない場合も含みます。

仮定を満たすすべての入力について、返り値と命令数を同じ実行から求めます。無効な読み出しやゼロ除算が起こらず、多項式の命令数で停止して可換ランク $r$ を返すと証明しました。出力はほかに行と列の添字が各 $r$ 個、各変数の代入値を表すラベルが計 $m$ 個です。この点での行列のランクは $r$ で、指定した小行列式は非零です。小行列式が下界を、改善できないと判定したときに探索を止めてよいという証明が上界を保証します。

$N=m+n+p+1$、$W=N^4+np(1+\min(n,p))(m+1)^{11}$ とおきます。

| プログラム | 次元・行列以外に必要な入力 | 各変数の代入値 | 命令数の上界 |
| --- | --- | --- | --- |
| `overQ` | 有理数体上で追加入力なし | $0,1,2$ | $O(W)$ |
| `withGrid` | 体の相異なる $32(m+2)^3$ 個の元 | 先頭の3元 | $O(W)$ |
| `anyField` | 演算と零判定ができる任意の体上で追加入力なし | $\mathbb F(u)$ の $1,u,u^2$ | $O(WN^{141})$ |

最初の2通りは $O(N^{14})$、最後は $O(N^{155})$ です。正方行列で $m\le n^2$ なら、最初の2通りは $O((n+1)^{25})$ とも評価できます。任意の体を扱う版でも、求めるのは元の体上の可換ランクです。補助変数 $u$ の有理関数を基礎体の演算で模擬するため、最悪の次数を見込んだ配列を使うこの版の直接実行は、小さな例でも非現実的です。

有理数の場合、入力の各分数のビット長の最大を $\ell$、$D=(\ell+1)10^{64}N^{47}$ とすると、既約な中間値はすべて $2D+3$ ビット以内です。約分前の積・分子・分母と、実際の演算に対応するユークリッド互除法の中間値・反復回数も証明の対象です。

[形式証明のガイド](lean/README.ja.md) に、上界の式、コストの定義、主定理から読む順序、Lean での使用例をまとめました。計算モデルは単位コストの算術・比較・配列1要素へのアクセスを用いる高水準の擬似コードです。チューリング機械上のビット計算時間は論文で別途論じています。実機の実行時間、メモリ配置、[Python の参照実装](rank2.py) は Lean の保証範囲外です。

## 証明を検証する

[elan](https://github.com/leanprover/elan)、Git、Bash を用意します。[ツールチェーン](lean/lean-toolchain) と [依存関係](lean/lake-manifest.json) は Lean 4.28.0 と mathlib v4.28.0 に固定しています。初回はネットワーク接続が必要です。プロジェクト直下で次のコマンドを実行します。

```sh
cd lean
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe cache get \
  $(grep -h '^import Mathlib\.' *.lean | cut -d' ' -f2 | sort -u)
bash recheck.sh
```

[`recheck.sh`](lean/recheck.sh) は警告をエラーとしてビルドし、全176モジュールを `leanchecker` で再検査して主定理の依存公理を表示し、10件の動作テストを行います。[主定理の使用例](lean/UseTheorem.lean) もビルドの対象です。主定理と依存モジュールだけをビルドするには `lake build Edmonds` を使います。検査は既定で Lean の並列数を2に抑えます。メモリ使用量を減らすには `LEAN_NUM_THREADS=1 bash recheck.sh` を使います。[検証ログ](lean/verification.log) は依存パッケージのキャッシュを使い、プロジェクト自体をゼロからビルドした記録です。主定理で報告された公理は `propext`、`Classical.choice`、`Quot.sound` のみです。

## 変数が 2 回まで現れる場合との関係

[Edmonds（1967 年、244 ページ）](https://doi.org/10.6028/jres.071B.033) は、同じ変数が複数の位置に現れる行列のランクを効率よく計算できるかと問いました。[Aravind と Joglekar（2015 年、§5）](https://arxiv.org/pdf/1508.06511v1#page=12) は、各成分が体の定数か変数で、各変数が高々 2 回現れる正方行列を取り上げました。このような行列の行列式が恒等的に 0 かどうかを決定的多項式時間で判定できるか、というのが同節に挙げられた未解決問題の一つです。

この *read-twice* と呼ばれる行列では、変数ごとに係数行列の非零成分が高々 2 個なので、そのランクも 2 以下です。本アルゴリズムでは可換ランクを求め、行列の次数を下回るかどうかで判定します。係数行列が密でもランクが 2 以下なら扱えます。逆に、この場合も行と列をそれぞれ高々 $4m$ 本追加すれば、正方行列の行列式を保ったまま read-twice の形に変換できることを論文で示しています。この定理の仮定は各変数の係数行列のランクが 2 以下であることです。[別の論文](https://hexagonmath.org/2612.09187) では、この上限を任意の固定値とした場合の可換ランクを求めます。

## Python で試す

プロジェクトのディレクトリで Python 3.10 以降を使って実行します。有理数上の例は標準ライブラリだけで動きます。

```sh
python rank2.py --stdlib triangle.json
python rank2.py --stdlib --no-shortcuts chain7.json
python verify.py --stdlib
```

- [triangle.json](triangle.json) は 3 次交代行列で、可換ランクは 2 です。
- [chain7.json](chain7.json) は 15 次行列で、ランクが 14 から 15 に上がります。7 変数のうちどれか 1 つでも 0 に固定すると行列式は恒等的に 0 です。出力の `counts.graph_grows` が 2 であることから、ランクを上げる前に探索の基点を 2 回動かしたとわかります。`--no-shortcuts` は零判定を早める補助処理を無効にします。
- [verify.py](verify.py) は、小行列式を置換の和で直接展開して答えを照合します。標準ライブラリによる上記のテストは、小規模な 40 件と特別な構造を持つ例を扱います。

### なぜグラフを使うのか

7 変数の例では、原点から少数の変数だけを動かす方法ではランクを上げられません。そこで、まず現在の代入点で選んだ正則な小行列に関するシュール補行列に注目し、各成分が恒等的に 0 かどうかを調べます。

ある成分の入出力ブロックがすべて非零になったら、最大 5 変数への制限を調べます。どの制限でも値が恒等的に 0 で、もとの成分が非零なら、最大 3 変数の値を変えることで、ブロック間の相互作用を表す有向グラフに必ず新しい辺を追加できます。既存の辺を保つように動かすため、この移動は高々 $m(m-1)$ 回です。その間に非零の代入点を見つけるか、成分が恒等的に 0 であると確定できます。

### 7 変数の例を独立に検算する

[検算スクリプト](scripts/check_walkthrough.py) は `chain7.json` から行列を読み込み、行列式と 2 通りの経路での相互作用を SymPy で計算します。プロジェクトのディレクトリで、Python のアサーションを有効にしたまま実行します。SymPy が必要なのはこの検算だけです。

```sh
python -m pip install sympy==1.14.0
python scripts/check_walkthrough.py
```

行列式は $-(x_1\cdots x_7)^2$ です。図 1 では、第 2、第 3 変数を順に 1 にすると、辺が 1 本ずつ増えます。途中で $x_3=-1$ を選ぶと既存の辺が消えることも確認できます。Python 実装は添字の小さい順に調べるため、第 1、第 2 変数を先に 1 にします。どちらの経路でも、ランクは 14 のまま、ランクを上げるために変更が必要な変数の数が 7 個から 6 個、さらに 5 個と減ります。全変数に 1 を代入するとランクは 15 になります。

### 自分の行列を入力する

JSON ファイルを最後の引数で指定します。省略すると標準入力から読み込みます。例えば、対角成分が $x$ と $1+x$ の対角行列の入力は次のとおりです。

```json
{
  "A0": [[0, 0], [0, 1]],
  "terms": [[[1, 0], [0, 1]]]
}
```

`terms` には変数順に係数行列を並べます。すべての行列で行数と列数をそれぞれそろえ、どちらも 1 以上とします。成分は整数か `"2/3"` のような文字列で正確に指定します。追加の項目 `prime` に素数を指定すると、その標数で計算します。分母は指定した素数で割り切れないものに限ります。

| 出力 | 意味 |
| --- | --- |
| `rank` | 有理関数体上の可換ランク |
| `rows`, `columns` | 非零小行列式を与える 0 始まりの行番号と列番号 |
| `assignment` | `terms` の順に並んだ各変数の代入値 |
| `rank_history` | 各代入点でのランクの推移 |
| `counts` | 探索で行った各処理の回数 |

### 有限体と全テスト

仮想環境に [python-flint](requirements.txt) をインストールします。有理数の演算も高速になります。

```sh
python -m pip install -r requirements.txt
python rank2.py extension.json
python verify.py --full --report my-results.json
diff -u verification.json my-results.json
```

[extension.json](extension.json) は上の対角行列に `"prime": 2` を加えたものです。行列式 $x(x+1)$ は $\mathbb F_2$ のどちらの元を代入しても 0 になりますが、多項式としては非零なので可換ランクは 2 です。元の体でランクを達成できる場合でも、プログラムが拡大体を使うことがあります。正標数では、`modulus_coefficients` と `assignment` の各要素は、拡大体の定義多項式や代入値の係数を定数項から昇べき順に並べたものです。

[記録済みの結果](verification.json) は同じ 400 件を標数 0、2、3、5、101 のそれぞれで検算し、さらに [examples.py](examples.py) の例を検査したものです。擬似乱数を使うのはテスト入力の生成だけです。Python のアサーションを有効にしたまま実行してください。

## 配布ファイルの照合

展開直後のプロジェクトのディレクトリで、Linux では `sha256sum -c SHA256SUMS`、macOS では `shasum -a 256 -c SHA256SUMS` を実行します。チェックサム一覧自体を除く全ファイルが対象です。

## 論文を再コンパイルする

pdfLaTeX と TikZ を含む TeX Live を用意し、プロジェクトのディレクトリから以下を実行します。相互参照を確定するために pdfLaTeX を 3 回実行し、同梱の PDF を上書きしないように別のディレクトリに出力します。

```sh
mkdir -p .build
cd paper
pdflatex -no-shell-escape -halt-on-error -output-directory=../.build main.tex
pdflatex -no-shell-escape -halt-on-error -output-directory=../.build main.tex
pdflatex -no-shell-escape -halt-on-error -output-directory=../.build main.tex
```

出力先はプロジェクトのディレクトリから見て `.build/main.pdf` です。
