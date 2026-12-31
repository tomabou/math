# 係数行列の階数が 2 以下の Edmonds 問題

**Kazuki Matoya** · [English](README.md) · [主定理](Rank2/Compiled.lean) · [検証手順と記録](VERIFY.md) · [証明の案内](GUIDE.md) · [主定理からの参照経路](checks/Routes.md)

[Hexagon 2612.12918](https://hexagonmath.org/2612.12918) · [TeX](paper/main.tex) · [保証範囲と改訂履歴](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [13本の比較](https://github.com/tomabou/math/blob/main/hexagon/README.ja.md)

論文 [*A Deterministic Subcubic Algorithm for Edmonds' Problem with Rank-Two Coefficients*](paper/main.pdf) に付属する Lean 4 の形式証明です。第 11 節では、定理 1.1 と一様なプログラムの 2 つの出力モードの対応、および代入点や小行列を求める別の定理について説明します。

任意の可換体 $K$ と独立な可換変数について

$$
 A(X)=A_0+\sum_{i=1}^m X_i U_i V_i,\qquad
 A_0\in K^{n\times p},\quad U_i\in K^{n\times2},\quad V_i\in K^{2\times p}
$$

を考えます。計算する値は $K(X)$ 上の階数、すなわち行列式が非零多項式となる正方部分行列の最大サイズです。小さい有限体では、基礎体のすべての数値代入で階数がこれを下回る場合があります。

## 一様な主定理

[`Rank2.compiled`](Rank2/Compiled.lean) の数学的仮定は $0<\varepsilon$ だけです。精度番号と自然数の有限列を、出力モード、寸法、可換体と等号判定、入力データより先に一度だけ固定します。

$N=1+n+p+m$、$M=1+m$、$R=1+\min(m,np)$ とします。因数表示の入力に対し、体演算、比較、添字演算、配列一要素へのアクセスなどを単位とする最悪時の仕事量は次のようになります。

| モード | 保証される出力 | 任意の固定 $\varepsilon>0$ に対する上界 |
|---|---|---|
| `full = false` | 記号階数 | $O_\varepsilon(N^{9/4+\varepsilon}+M^{599/200+\varepsilon})$ |
| `full = true` | 記号階数と、それを保つ辞書順最小のマスク | $O_\varepsilon(N^{9/4+\varepsilon}+M^{7/2+\varepsilon})$ |

同じ実行で $O_\varepsilon(N^{9/4+\varepsilon}+M R^{5/4+\varepsilon}+R^{\beta+\varepsilon})$ も成り立ちます。$\beta$ は順に $599/200$、$7/2$ です。各変数の係数行列の階数が高々二と約束された密な入力には、走査と因数分解の $800(m+1)np+400N$ を加えます。定数行列には制限がなく、零次元も含みます。

* [`Rank2.compiled_strict`](Rank2/Compiled.lean) は $\varepsilon=1/1000$ で、因数表示の入力に対する $N$ の指数を $2.996$ と $3.501$ に具体化します。
* [`Rank2.compiled_width`](Rank2/OnFactors.lean) は $n+p=O(M)$ の場合を含め、変数の個数だけで費用を評価できる条件を示します。
* [`UniformResult.Statement`](Rank2/UniformResult/Statement.lean) は、**一回の実行**で得る答え、仕事量、高さの最大値を結び付けます。高さの計器を替えても答えと仕事量は変わりません。
* [`Complete.Binary`](Rank2/Complete/Binary.lean) と [`Lengths`](Rank2/Complete/Lengths.lean) は、有理数上の中間値と演算中の一時整数を含む二進長を入力長の多項式で抑えます。

## マスクの意味

零のビットはその変数を零に固定することを表します。変数を入力順に見て、不使用の零を一より優先します。[`Pencil.Solution`](Rank2/Complete/Support.lean) は、残した各変数の不可欠性と、階数を保つ全マスク中での辞書順最小性を保証します。さらに、対応する台を持つ最大次小行列式の非零項と、台上に指定した異なる二つの非零元だけを用いる実現点の存在が従います。

例えば $\operatorname{diag}(X_0+X_1,X_0+X_2)$ では `[false,true,true]` が返ります。要素数がより少ない `[true,false,false]` も階数を保ちます。[この例の形式証明](Rank2/Device/Example.lean) があります。Lean の添字は零始まり、論文は一始まりです。

入力寸法ごとにプログラムを選ぶ別定理では、[三値代入と小行列の添字](Rank2/Forest/GridCanonical.lean) や [包含極小の台と指数配列・符号付き係数](Rank2/Forest/GridComplete.lean) を実際に返します。論文第 9.6 節で縦横比に応じて絞った上界、第 9.7、9.8 節で台の大きさや階数の増加量に応じて絞った上界、第 10 節の射影線形デルタマトロイドへの応用は自然言語の論文で証明したもので、一様な Lean 主定理の主張には含まれません。

## 検証

Git、Bash、`sha256sum`、[elan](https://leanprover-community.github.io/get_started.html) を準備し、リポジトリ直下から次を実行します。

```sh
cd rank2-edmonds
bash verify.sh
```

Lean 4.34.1 を使います。初回は固定した依存関係と mathlib のキャッシュをネットワークから取得します。全体のビルドと新しい環境でのカーネル再検査には数時間と十分なディスク容量を見込んでください。依存関係とキャッシュを準備済みなら `bash verify.sh --cached` を使えます。個別の検査と実測値は [VERIFY.md](VERIFY.md)、入口から証明をたどる順序は [GUIDE.md](GUIDE.md)、個々の定理の日本語解説は [詳細案内](DETAILS.ja.md) にあります。

主結果は漸近的な存在定理で、実用的な大きさの定数表は配布していません。[Examples.lean](Examples.lean) では小さい計算例と実装の部品を試せます。

[vendor/OAI](vendor/OAI) には OpenAI Math のソースを変更せずに収録しています。[出典とリビジョン](vendor/ORIGIN.md) および [Apache License 2.0](vendor/LICENSE) を参照してください。[Rank2/Integral.lean](Rank2/Integral.lean) で整数係数の行列積定理を使います。証明と資料の作成および確認には OpenAI Codex を利用しました。
