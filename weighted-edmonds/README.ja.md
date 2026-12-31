# 重み付き可換行列式の次数の強多項式時間計算

[Hexagon 2612.10471](https://hexagonmath.org/2612.10471) · [保証範囲と改訂履歴](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [14本の比較](https://github.com/tomabou/math/blob/main/hexagon/README.ja.md)

Kazuki Matoya · [English](README.md) · [論文との対応](docs/Lean-map.md) · [検証の詳細](docs/Verification.md)

論文 [*A Strongly Polynomial Algorithm for Weighted Edmonds' Problem with Bounded Coefficient Rank*](paper/main.pdf)（[LaTeX ソース](paper/main.tex)）の形式化です。論文は行列の次数を $n$、変数の数を $m$ と書きます。以下では Lean の記号に合わせて逆にしています。

定理 1.1 に対応する [`WeightedEdmonds.strong_degree`](WeightedEdmonds.lean#L20) は重み付き次数を求めます。行列式が非零の場合、[定理 14.1 に対応する補足定理](checks/Witness.lean#L358) では、最適な指数ベクトルと、それを一意の最適解にする短い重みベクトルも求めます。Lean 4.28.0 と Mathlib v4.28.0 を使います。

論文では第2〜14節で数学的証明を完結させ、第15節で形式化との対応を説明します。短い重みへの帰着は命題13.1と第14節、符号付き更新の構成は第4・6・12節を参照してください。

## 主定理の読み方

体 $K$、$m$ 次正方行列 $C,A_1,\ldots,A_n$、符号付き整数 $w_1,\ldots,w_n$ を考えます。$X_i$ は独立な可換変数です。各 $\operatorname{rank}_K A_i\le d$ を仮定し、$C$ の階数は任意です。

$$
P=\det\left(C+\sum_{i=1}^n X_i t^{w_i}A_i\right)
\quad\in K[X_1,\ldots,X_n][t,t^{-1}].
$$

**各 $d$ に対し、全ての体と入力に共通の一つの決定的プログラム $p$ と自然数 $c,t'$ が存在します。** 体は Lean の `K : Type` と `[Field K]` で表します。$d$ だけを固定し、$n,m,w$ や体に応じてプログラムを選ぶことはできません。

- $P=0$ のとき出力は `none` に対応する $(0,0)$ です。それ以外は $a=\deg_t P$ に対して `some a` に対応する $(1,a)$ です。$a$ は負でも構いません。$X_i$ の等しい項の相殺を反映したローラン多項式で判定します。
- 実行履歴の長さは $(n+m+2)^c$ 以下です。重みの大きさやビット長はこの上界に入りません。
- $K=\mathbb Q$ では、同じ実行で全命令の引数・結果と最終出力に現れる各スカラーのビット長が $(L+2)^{t'}$ 以下です。$L$ は $n,m$、符号付き重み、全行列成分を一度ずつ数える [`inputBits`](WeightedEdmonds/Model/BitLengths.lean) です。有理数は既約分数の符号付き分子と正の分母のビット長の和を数えます。配列の長さと添字も評価対象です。

[`Raw` と `Degree`](WeightedEdmonds/Algorithm/Input.lean) が入力の条件と結果の仕様です。[`weightedPencil`](WeightedEdmonds/Scaling/Pencils.lean) で各成分を定め、Mathlib の行列式を取ります。実行時に渡す [`Strong.input`](WeightedEdmonds/Compression/Weights.lean) は $n,m,w,C,(A_i)_i$ のみです。階数の証明、因子分解、標数、重み長の上界は入力に含めません。

## 同じ実行から答えとコストを得る仕組み

[`Cost.Prog`](WeightedEdmonds/Model/Syntax.lean) の構文は、基本命令、逐次合成、対、条件分岐、配列作成、反復の六つです。任意の関数呼出しや費用の指定を入れる構文はありません。体と添字の定数命令は $0,1$ だけです。整数の商・剰余、桁の抽出、ベクトルの一括比較を行う命令はありません。

[`Cost.Trace.execute`](WeightedEdmonds/Model/Trace.lean) は結果 `out` と時系列の `events` を返します。一命令を一件として、主定理は `events.length` そのものを評価します。別に帰納法に使う `Prog.run H` があり、`exact_run` は全プログラム・全入力・任意の計測関数 $H$ について両者の結果と時間の一致を証明します。$H$ は解析用で、プログラムも履歴の生成も参照しません。

| 操作 | 履歴に残る基本操作 |
|---|---|
| 二項の体演算、符号付き整数の二項演算と比較 | 二つの成分の読出しと演算の計3件 |
| 逆元 | 零判定、分岐、非零元の反転または零の生成 |
| 配列参照 | 配列と添字の読出し、長さ取得、比較、分岐、一要素の読出しまたは零の生成 |
| 対 | 両方の計算と二つのハンドルの格納 |
| 条件分岐 | 条件の計算、分岐、選ばれた枝の計算 |
| 長さ $r$ の配列作成 | 長さの計算、固定4件、各 $i<r$ の本体と6件ずつ |
| $r$ 回の反復 | 回数と初期状態の計算、固定4件、各回の本体と8件ずつ |

配列はハンドルを共有します。配列作成では各要素の計算と書込みを数え、どちらのループでも最後の比較と終了分岐まで数えます。`run.Safe` により、実際の逆元命令は非零、配列の読出しは範囲内、自然数の減算や整数からの添字変換も許容範囲内です。

[`UCost.P`](WeightedEdmonds/Model/Programs.lean) は、同じ構文のプログラムについて、値・時間・中間値の大きさを同時に要求します。例えば [行列積](WeightedEdmonds/Model/Matrix.lean)、[ピボット探索と行列式](WeightedEdmonds/Model/Determinant.lean)、[有限探索](WeightedEdmonds/Model/Iteration.lean)、[反復](WeightedEdmonds/Model/Loops.lean) をこれらの基本操作から組み立てます。

## 可換ランクの手法との関係

可換ランクで使った、各係数の階数から一変数当たりの次数を抑え、少数の変数に制限した局所データを使う考え方が土台です。重み付きでは、相殺により先頭項が消えたときにも次の桁を処理できるよう、先頭から何層の係数を正確に保持しているかを追跡します。

補助変数を含めた変数の個数を $N$、次数上限を $r$ とすると、保持精度の基準は $B=Nr+1$ です。重みを倍にする操作は $t\mapsto t^2$ なので精度も $2B$ になります。一桁分の各座標の補正で失う精度は高々 $r$ です。全座標の補正後も $2B-Nr\ge B$ が成り立つため、精度を $B$ に戻して次へ進めます。この不変条件と、全係数表を作らずに補正するための展開点の探索が重み付きで加わる部分です。

## 外側の手続き

`Deg(q)` は重み $q$ に対する [二進スケーリングのプログラム](WeightedEdmonds/Algorithm/Binary.lean) です。以下は [`Isolation.walk` と `Isolation.complete`](WeightedEdmonds/Algorithm/Recovery.lean) の制御を示します。実際の演算数は Lean の構文から得ます。

~~~text
Deg(零ベクトル) が none なら (0, 0) を返す
v ← 圧縮した重み
M ← n d² + 1
u ← 長さ n の零ベクトル
S(a) ← 2 Deg(Mv + a) − Σᵢ aᵢ²
M 回繰り返す
    S(u の第 i 成分を j に替えたもの) > S(u) となる組 (i, j) を探索する
    見つかれば u の第 i 成分を j に替える
    見つからなければ u を保つ
(1, Σᵢ wᵢ uᵢ) を返す
~~~

各回で調べるのは $1\le i\le n$ と $0\le j\le d$ です。`Deg` は非零の枝では整数部分を使います。各座標の作成、比較、探索、再計算を含む全ての呼出しが費用に入ります。

## 主定理からたどる証明

1. [`UFast.strong`](WeightedEdmonds/Algorithm/Composition.lean) が重み圧縮、次数計算と復元を一つのプログラムに合成します。主定理がその時間・高さ評価を実行履歴上の上界に変換します。
2. [`compress`](WeightedEdmonds/Compression/Weights.lean) は $\lVert z\rVert_1\le 2m$ の整数ベクトルに対する $w\cdot z$ の符号を保存する重み $v$ を構成します。各成分のビット長は $n,m$ の多項式です。[格子簡約](WeightedEdmonds/Compression/Reduction.lean) と [整数行列の消去](WeightedEdmonds/Compression/FractionFree.lean) にかかる演算も計上します。行列式の総次数は $m$ 以下なので、最大化する単項式の集合が同点も含めて保存されます。
3. [`Isolation.complete`](WeightedEdmonds/Algorithm/Recovery.lean) が元の目的値を復元します。非零の場合に重み $v$ での次数を $D(v)$ と書き、$M=nd^2+1$ とします。$u=0$ から出発し、一座標を $0,\ldots,d$ のいずれかに変えて $2D(Mv+u)-\lVert u\rVert_2^2$ が増す変更を探します。整数値は初期値から高々 $nd^2$ しか増えず、改善できなければ $u$ は最適単項式の指数です。各次数計算を課金し、最後に元の重みで $w\cdot u$ を計算します。
4. [二進スケーリング](WeightedEdmonds/Algorithm/Binary.lean) は精度の倍化と一座標の補正を繰り返します。各変数の次数が $d$ 以下なので一回の補正で失う精度は高々 $d$ です。[支持集合による参照計算](WeightedEdmonds/Scaling/Support.lean) の全単項式を実行時に列挙する必要はありません。[局所表の復元](WeightedEdmonds/Tables/Reconstruction.lean) と [展開点の決定的な探索](WeightedEdmonds/Search/Selection.lean) の費用を含めて [`for_class`](WeightedEdmonds/Algorithm/Resolver.lean) まで証明します。
5. [標数による分岐](WeightedEdmonds/Algorithm/Characteristic.lean) では $1$ の反復加算と零判定を使います。補助的な有理関数体を使う場合も、[多項式演算](WeightedEdmonds/Model/PolynomialRing.lean) と [体演算の実現](WeightedEdmonds/Model/Realization.lean) で元の体上の費用に戻します。[候補ごとの反例体の選択](WeightedEdmonds/Algorithm/Diagonal.lean) は証明内で体に関する全称量化を扱うために使います。

この成果物は固定した $d$ ごとのアルゴリズムの存在証明です。固定する有限データなどの選択に古典論理を使います。$d$ を入力として実行コードを生成する手順や実用的な指数の評価、機械語でのビット演算総数は主定理に含めていません。

## 検証

依存ライブラリのリビジョンは `lake-manifest.json` に固定しました。展開したディレクトリで以下を実行します。独立再検証スクリプトには Python 3.9 以降を使います。

~~~sh
lake exe cache get
bash scripts/verify.sh --replay
~~~

`recheck.py` は`SHA256SUMS` に記載された Lean ソース・設定ファイル・検証プログラムの SHA-256 を照合し、既存のプロジェクトのビルドを除外して、新しい一時ディレクトリに本体120モジュールを依存順にコンパイルします。警告をエラーとして扱い、主定理の公理一覧を照合します。`--replay` を付けると `leanchecker` を使ってプロジェクト内の宣言をカーネルで再検査します。並列数の既定値は2で、`-j 1` で逐次検証になります。

`--replay` を省略すると本体のビルドと [仕様の照合](checks/Audit.lean)・[最適単項式の補足定理](checks/Witness.lean) までを実行します。通常の Lake ビルドで主定理のみを検証することもできます。

~~~sh
lake build
lake env lean WeightedEdmonds.lean
lake env leanchecker -v WeightedEdmonds
~~~

主定理の依存公理は `propext`、`Classical.choice`、`Quot.sound` のみです。
