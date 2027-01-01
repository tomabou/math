# Lean 主定理の読み方

[主定理](Edmonds.lean) · [主定理の使用例](UseTheorem.lean) · [検証ログ](verification.log) · [論文の第10・13節](../paper/main.pdf) · [English](README.md)

## 1. 何を入力し、何を返すか

[Edmonds.lean](Edmonds.lean) の末尾にある主定理から読み始めます。名前空間は `SymbolicRank` です。

```lean
theorem edmonds_rank_two :
    ∃ c : Indexed.Controllers, c = Indexed.algorithms ∧ Indexed.Specification c :=
  ⟨Indexed.algorithms,rfl,Indexed.realized.spec⟩
```

まず、[RPrograms.lean](RPrograms.lean) で3通りのプログラムを固定します。どれも有限の構文木であり、体、次元、係数の値、ビット長を先に知る必要はありません。`compiled` はプログラム本体とその証明を組にして構築します。利用側の証明で巨大な構文木が展開されないよう、定義には `opaque` を付けています。右辺は Lean が検査し、プログラムは実行できます。

入力は $A(x)=A_0+\sum_{i=1}^m x_i A_i$ です。[`Input.rankTwo`](Interface.lean) は $i=1,\ldots,m$ について $\mathrm{rank}(A_i)\le2$ という仮定です。定数項 $A_0$ には制限がありません。各行列は $n$ 行 $p$ 列で、変数・行・列がゼロの場合も含みます。

`Specification` には、任意の体で使う `arbitrary`、体の相異なる $32(m+2)^3$ 個の元を渡す `supplied`、有理数専用の `rational` という3つの保証があります。最初の2つは体演算と決定可能な等号を仮定し、実際のプログラムがスカラーに対して使う判定は零判定だけです。入力のランク制約と指定された格子の相異性は呼出し側の仮定です。

[`Solves`](Edmonds.lean) が保証する返り値の先頭は、独立な可換変数の有理関数体上で定義した [`commRank`](Minors.lean) です。ランクを $r$ とすると、残りの出力は行添字と列添字が各 $r$ 個、代入値を表すラベルが $m$ 個です。[`answerWord`](RInput.lean) との等式により、空配列のときも出力形式が決まります。代入点でのランクも $r$ であり、指定した小行列式は非零です。一般の体では代入点だけが拡大体に属し得ます。

### 具体例を実行する

$A(x)=\operatorname{diag}(x/2,(x-2)/3)$ は行列式が $x(x-2)/6$ なので、$0,1,2$ のうち $x=1$ だけがランク2を達成します。以下を一時ファイルに保存し、ビルド後にこのディレクトリから `lake env lean ファイル名.lean` を実行します。

```lean
import Edmonds
open SymbolicRank SymbolicRank.Edmonds SymbolicRank.Uniform SymbolicRank.Indexed

def pencil : Input 1 2 2 ℚ :=
  ⟨!![0, 0; 0, -2/3], fun _ => !![1/2, 0; 0, 1/3]⟩

example : pencil.rankTwo := by
  intro i
  simpa using Matrix.rank_le_card_width (pencil.B i)

#eval
  let out := algorithms.overQ.run (dims 1 2 2) (Tape.init pencil.data)
  (out.val.fst.nat, (out.val.snd.snd.snd.atIdx 0).nat, out.cost)
```

出力 `(2, 1, 2048906)` は、ランク、選ばれたラベル、実際に数えた命令数の順です。この入力での命令数を一般の計算量の証明に使うことはありません。

## 2. 結果とコストを同じ実行に結び付ける仕組み

[`Cmd.run` と `Finishes`](RProof.lean) が核です。`let out := c.run env s` で一度だけ結果を定め、`out.val` で答え、`out.cost` で命令数、`out.tape` で最終スカラー配列を参照します。同じ入力で同じ結果と配列に至る有限の実行も要求します。[`Stops`](UTermination.lean) には不正なスカラー参照やゼロ除算を許す規則がありません。

計算を2つの形で記述しています。

- [`Job`](UCore.lean) は、どのスカラーを読み、どの演算や零判定を行い、どちらに分岐するかを記述します。行列の数学的な意味を証明しやすい形です。
- [`Cmd`](RCore.lean) は、配列のどこを読むか、添字をどう計算するかまで含む擬似コードです。任意の Lean 関数や、好きな実行時間を埋め込む命令はありません。[評価器](RCostExec.lean) が選ばれた分岐だけを実行し、[式の評価](RCostTerm.lean) も含めて命令数を足します。

両者は [`Same`](RReal.lean) により、演算の種類と引数、零判定の両方の継続、ループの各反復まで対応します。体演算が $g$ 回、零判定が $z$ 回、反復などの制御イベントが $v$ 回なら、$E=6g+4z+4v$ とおきます。[`Cmd.exec_spec`](RCost.lean) が、添字や配列処理も含めた命令数 $T$ について

$$
E\le T\le K_c(E+1),\qquad K_c=\texttt{c.factor}
$$

を証明します。$K_c$ は入力に依存しない構文上の定数です。式のコスト上界を保存するときも、元の構文木から再計算した値と一致する証明が必要です。

例えば、添字式2個の評価費用が $a,b$ なら、体演算の命令は読出しと新しいセルへの書込みを含めて $10+a+b$ です。行列積、掃き出し、集合の走査、探索を一括で実行する命令はありません。1セルにはスカラー、添字、または参照を置きます。集合はブール値のマスクを用い、全要素を比較するには各要素を調べます。添字の乗除算は配列の幅、位置、固定次数の大きさの計算などに使い、体の値を巨大整数に詰め込みません。

## 3. 部分手続きから計算量を合成する

| 手続き | 数学的な正しさと回数 | 添字操作を含むプログラム |
| --- | --- | --- |
| 表の作成・走査 | [ULoop](ULoop.lean) | [RBuild](RBuild.lean)、[RLoop](RLoop.lean) |
| 内積と行列演算 | [UMatrix](UMatrix.lean) | [RMatrix](RMatrix.lean) |
| 掃き出し | [UElim](UElim.lean) | [RElim](RElim.lean) |
| 係数行列の分解 | [UFactor](UFactor.lean) | [RFactor](RFactor.lean) |
| 局所探索 | [UTinySolve](UTinySolve.lean) | [RTinyJob](RTinyJob.lean) |
| 入出力の活性化 | [UScalar](UScalar.lean) | [RScalar](RScalar.lean) |
| ランクの引き上げ | [URank](URank.lean) | [RRank](RRank.lean) |
| 代入点の圧縮・小行列の決定 | [UShort](UShort.lean) | [RShort](RShort.lean) |
| 補助体の演算の模擬 | [USim](USim.lean) | [RSim](RSim.lean) |

$N=m+n+p+1$、$W=N^4+np(1+\min(n,p))(m+1)^{11}$ とします。Lean の `size m n p` は $N-1$ です。[UEntry.lean](UEntry.lean) の式はイベントの重み $E$ の上界 $U$ で、実際の命令数の上界は $K_c(U+1)$ です。

- 有理数または格子を渡す場合には $U=10^{29}W$ です。
- 格子を渡さない一般の体では $U=10^{230}WN^{141}$ です。補助体の元を次数 $d=10^{64}N^{47}$ 以下の分子と分母で表し、演算のたびに短い表示を連立一次方程式で求めます。この費用が $O((d+1)^3)$ なので、指数が141だけ増えます。

[RBounds.lean](RBounds.lean) はそれぞれ $O(N^{14})$、$O(N^{155})$ を導きます。正方行列かつ $m\le n^2$ のとき、前者は $O((n+1)^{25})$ でも抑えられます。

## 4. 有理数のビット長

入力の既約分数のビット長の最大を $\ell$ とし、空ならゼロとします。`Input.limit` は $D=(\ell+1)10^{64}N^{47}$ です。[`SmallRationals`](RProof.lean) は次を保証します。

- 演算で読んだ値、零判定の対象、各結果は $2D+3$ ビット以下です。スカラー配列は末尾への追記だけを行うので、最終配列には過去の演算結果がすべて残っています。
- 通常の分数演算で約分前に生じる積と分母の絶対値は $2^{2D}$ 以下、分子は $2^{2D+1}$ 以下です。[RatTrace.lean](RatTrace.lean) で既約分数との対応も示します。
- [UGcd.lean](UGcd.lean) は、約分に使うユークリッド互除法の商・余りなどの大きさと、全体で高々 $g(4D+1)$ 回という反復上界を示します。最大公約数が得られた後の2回の割り切れる除算は、この反復回数とは別です。

形式証明の対象は、この計算モデルでの命令数と有理数の大きさです。物理的なメモリ配置や機械語、任意の多倍長整数ライブラリの実装、チューリング機械での総ビット計算時間、Python 版、論文第11節の拡張は対象外です。

## 5. 再現方法

[セットアップ](../README.ja.md#証明を検証する) の後、`bash recheck.sh` が全モジュールを再検査し、[RTests.lean](RTests.lean) の10件を実行します。テストでは返り値、スカラー配列、コスト不等式を照合します。小さな行列には3値の全探索と余因子展開も使います。一般体版は次数上界が極めて大きいため、模擬計算の部分を次数2でテストします。一般入力の正しさと上界は主定理で証明しています。

検証ログには次の追加検査も含めています。全体のビルド後に実行します。1行目は依存ライブラリを含めて主定理とその全依存先を空の環境から再検査し、2行目は使用例とテストを再検査します。

```sh
LEAN_NUM_THREADS=1 lake env leanchecker --verbose --fresh Edmonds
LEAN_NUM_THREADS=1 lake env leanchecker --verbose UseTheorem RTests
```

全件を一つのプロセスで実行した際、Lean 4.28.0 のインタプリタが終了処理で異常終了する場合がありました。配布スクリプトでは2変数の例を独立したプロセスで動かします。検算で使う全探索と配列の照合は、証明対象のアルゴリズムに含まれません。

