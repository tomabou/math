# 固定個の行列式の和に対する決定的恒等性判定（変数の係数行列のランクが有界な場合）

**Kazuki Matoya** · Lean 4.28.0 · mathlib v4.28.0 · プロジェクト 0.1.0

[日本語論文](paper/main-ja.pdf) · [日本語 TeX](paper/main-ja.tex) · [English paper](paper/main.pdf) · [English TeX](paper/main.tex) · [論文情報](paper/RECORD.md) · [BibTeX](paper/citation.bib)

[主定理](DetSumPIT.lean#L48-L93) · [論文と Lean の対応](docs/Lean-map-ja.md) · [証明の概要](docs/Proof-ja.md) · [疑似コードと計算量](docs/Cost-ja.md) · [English](README.md)

二つの行列で主小行列式が $2^n-1$ 個まで一致しても、最後の一つだけが異なることがある。では、固定個の $n$ 次正方行列について、各行列の主小行列式を並べたベクトル間の線形関係を、$2^n$ 個の成分を列挙せずにすべて求められるだろうか。

[系6.1](paper/main-ja.pdf#page=14) では、この関係空間の基底を決定的多項式時間で求める。鍵となるのは、どの重みに対しても同じ評価点を使って行列式の和の恒等性を判定できることである。

## 主定理

**任意の固定した自然数 $s,d$ に対し、任意の体 $K$ 上で、次の恒等式を決定的多項式時間で判定できる。**

$$
\sum_{j=1}^s c_j \det\!\left(A_{j0}+\sum_{i=1}^n X_i A_{ji}\right)=0
\quad\text{in }K[X_1,\dots,X_n],
\qquad \operatorname{rank} A_{ji}\le d\quad(i\ge1).
$$

重みと定数行列は任意で、項ごとに異なる次数の行列を許す。出力は形式多項式がゼロのとき $1$、非零のとき $0$。有理数では中間値のビット長も入力長の多項式で抑える。

## 論文の読み方

[図1](paper/main-ja.pdf#page=3) の例では、原点のまわりで1座標だけ動かしても二つの行列式の差が見えない。中心を移すと、1座標の変更で差が見える。第2〜4節でこの考え方を評価行列のランクに結び付け、[第5節](paper/main-ja.pdf#page=9) で実際の判定手順、[第6節](paper/main-ja.pdf#page=10) で操作数と中間値の大きさを示す。

証明は [付録Aの共通中心定理](paper/main-ja.pdf#page=14) まで含め、論文だけで完結する。基底を出力する手順は論文で別に証明した。[検証済みの Lean 主定理](https://github.com/tomabou/math/blob/03a08dc173b9beb14ae26e0dd7b71c84de6d29e5/determinant-sum-pit/DetSumPIT.lean#L48-L93) は恒等性判定とその計算量、有理数のビット長上界を扱う。形式化の範囲は [論文末尾](paper/main-ja.pdf#page=20) を参照。

## 検証

[elan](https://github.com/leanprover/elan) と Git、Bash を用意し、[tomabou/math](https://github.com/tomabou/math) のルートで実行する。[隣のプロジェクト](../edmonds-coefficient-rank/) を Lake のパス依存として参照する。

~~~sh
cd determinant-sum-pit
bash scripts/verify.sh --cache
~~~

`lake build` で証明をビルドできる。[検証スクリプト](scripts/verify.sh) はさらに、全宣言の公理依存、[有限体などの検証例](scripts/Examples.lean)、`leanchecker` による各モジュールのカーネル再検査を実行する。`--fresh` を付けると依存先も空の環境から再検査する。手順と監査範囲は [検証ノート](docs/Verification.md) にまとめた。

## 主定理の読み方

[`BoundedRank.fixed_sum_pit`](DetSumPIT.lean) では、$s,d$ の直後に探索用の固定データ、初期計算、時間とビット長の上界多項式、体上のプログラムと有理数用のプログラムを存在量化する。その後で体、行列の最大次数 $m$、変数数 $n$、すべての入力を全称量化する。

| Lean の名前 | 内容 |
| --- | --- |
| [`Problem`、`ValidInput`、`polynomial`](PITShape.lean) | 使用する位置のフラグ、重み、係数配列から入力を定義する。各項の使用位置は任意。全位置を使う場合は `PIT.full` を使う。 |
| [`pad` の計算](PITPad.lean) | 定数行列に単位行列、変数係数にゼロ行列を補って共通次数にそろえる。未使用欄の初期値は任意。 |
| [`fieldCode`](PITField.lean) | 有限体を含む任意の体に対応する。$K(t)$ 上の探索を、係数配列と $K$ 上の基本演算に変換する。 |
| [`ratCode`](PITRational.lean) | 有理数上で直接計算する。プログラム自体は入力のビット上界を受け取らない。 |
| [`Outcome`](../edmonds-coefficient-rank/ModelMachine.lean) | 出力、基本操作数、算術の入出力の高さの最大値を一つの実行記録として返す。 |
| [`Startup`](PITPlan.lean)、[`payload`](PITRational.lean) | 反復回数、格子幅、バッファ容量の初期計算も課金する。入力中の有理数の符号、分子、分母の総ビット数を定義する。 |

初期計算と本体を合わせた時間は $T(m+n)$ 以下。入力の各有理数が $H$ ビット以内なら、中間値は $B(m+n+H)$ ビット以内である。定理は $H$ に全スカラーの総ビット数を使った上界も含む。既約分数、約分前の整数対、互除法の剰余に適用できる。添字とカウンタのビット数も演算回数で抑える。

[数学的な探索](PITSearch.lean) は、少ない座標だけ動かした評価行が基底になるという [補題](PITShift.lean) と、[応答行列の小行列式の次数評価](PITResponse.lean) に基づく。基底と小行列式は正当性の証明に使い、計算時には元の加重和を評価する。[数値行列式](PITDeterminant.lean) も [基本操作から構成](PITDetCost.lean) する。

固定パラメータ用の有限テスト族の存在は [共通中心定理](../edmonds-coefficient-rank/BDSearch.lean) とその依存先から得る。任意の $s,d$ を入力して実用的なテスト表を生成する機能や、$s,d$ に依存しない時間多項式は主張していない。成果物はコスト付き疑似コードの形式証明である。
