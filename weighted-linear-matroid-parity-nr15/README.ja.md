# 重み付き線形マトロイドパリティの決定的 $\widetilde{O}_{\varepsilon}(nr^{3/2+\varepsilon}\log(2+W))$ 時間アルゴリズム

[日本語論文](paper/main-ja.pdf) · [TeX](paper/main-ja.tex) · [概要](paper/abstract-ja.txt) · [English paper](paper/main.pdf) · [BibTeX](paper/citation.bib) · [英日対照表](paper/paper-labels.tsv)

**[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X)** · Lean 4.34.1 · [English README](README.md) · [主定理](Elementary15.lean#L21) · [検証記録](VERIFICATION15.ja.md)

重み付き線形マトロイドパリティについて、[先のスケーリング法](https://hexagonmath.org/abs/2701.00763v1)の行数の指数を $5/3+\varepsilon$ から $3/2+\varepsilon$ に改善します。局所応答の基底を作るために重み付き問題の解法を再帰的に用いる着想は、著者が[重み付き線形デルタマトロイド交差](https://hexagonmath.org/abs/2701.00775v1)の研究で先に得たものです。今回は一桁の処理を呼び出し、終了時の交換表を利用します。入力の重みを全桁処理するのは外側のループだけです。

## 主結果

**[基本操作による主定理](Elementary15.lean) と [階数による主定理](NR15.lean) を収録しています。** 正の寸法 $r,n$ での計算量は任意の固定した $\varepsilon>0$ に対し

$$O_{\varepsilon}\!\left(nr^{3/2+\varepsilon}\operatorname{polylog}(n+r)\log(2+W)\right)$$

です。正当性と費用の上界を、同じ決定的プログラムの同じ実行について証明します。

## どの主張を検査するか

| ファイル | Lean での主張 |
|---|---|
| [Elementary15.lean](Elementary15.lean) | `NR15.weighted_linear_matroid_parity_elementary` は、基本操作の規則による実行の導出、選択した元の列ベクトルの一次独立性、最大重み、自然対数での計算量を同時に示します。 |
| [NR15.lean](NR15.lean) | `NR15.weighted_linear_matroid_parity` が最適性と実行時間の結論をすべて展開します。 |
| [NaturalLog15.lean](NaturalLog15.lean) | `NR15.weighted_linear_matroid_parity_log` は通常の自然対数で $(\log(n+r))^d\log(2+W)$ と書いた場合の定理です。 |
| [Independence15.lean](Independence15.lean) | `NR15.weighted_parity_independent` は選択した元の列ベクトルの一次独立性をそのまま Mathlib の `LinearIndependent` で述べます。 |
| [Execution15.lean](Execution15.lean) | `NR15.weighted_parity_execution` は並べ替え、探索、出力の各段階と、総費用の等式まで明示します。 |
| [NR15/Route/Build.lean](NR15/Route/Build.lean) | `NR15.Route.constructed` と `NR15.solved` が中間帯のアルゴリズムを指数改善、桁処理、外部仕様につなぎます。 |
| [NR15/Digit/Goal.lean](NR15/Digit/Goal.lean) | `NR15.Goal` は主定理と同じ仕様です。`Digit.Published.goal` が元の列順と元の行数に上界を戻します。 |

体 $F$ と $\varepsilon$ を固定すると、行列の寸法、列対の付け方、重み、上界 $W$ に依存せず、プログラムと定数 $C,d$ を一度だけ選べます。型クラスは `Field F` と `DecidableEq F` です。体上の等号は差の零判定で実現できます。標数、体の濃度、入力行列の行の独立性に追加の仮定はありません。

入力は $r$ 行 $n$ 列の行列 $A$、$p$ 個の対の符号付き整数重み $w$、列番号への全単射 $\pi:\mathrm{Fin}(p)\times\mathrm{Bool}\simeq\mathrm{Fin}(n)$ です。従って $n=2p$ です。負の重みや零の重みも許し、複数の対が同じ重みを持っても構いません。$W$ は $|w_i|\le W$ を満たす任意の自然数で、実行には渡しません。

返り値のうち真のビットに対応する集合を $J$ とすると、$J$ の対の全列を集めた部分行列の階数は $2|J|$ です。この条件を満たす任意の $K$ について $\sum_{i\in K}w_i\le\sum_{i\in J}w_i$ となります。範囲外のビットはすべて偽です。`∃! result` が保証する一意性は、プログラムが返すマスクと費用の組についてです。最適解に同点があっても構いません。

階数による主定理では $L(x)=\lfloor\log_2(x+2)\rfloor$ とし、正の寸法で費用を $Cnr^{3/2+\varepsilon}L(n+r)^dL(W)$ 以下とします。零次元の場合は定数時間で空集合を返します。

## 小さな例

[Worked15.lean](Worked15.lean) では、列対が $(e_1,e_2),(e_1,e_3),(e_2,e_4)$ である 4 行 6 列の問題を取り上げます。重みが $(5,3,3)$ のとき、1 番目の対を選ぶと、残るどちらの対も共通の列を持つため追加できません。2、3 番目を選ぶと総重みは 6 になります。`fast_example` は任意の体と列配置で出力の先頭 3 ビットが $011$ になると証明します。重みを $(3,3,-2)$ に変えると最適解は二つあります。`tied_example` の結論は $100$ または $010$ です。いずれも主定理から同じプログラムの出力を導き、監査と時間上界も確認します。

## 再検証

この README と [lean-toolchain](lean-toolchain) があるディレクトリで実行します。Linux または WSL、elan、Git、Python 3、GNU coreutils を使います。Lean 4.34.1 と Mathlib の版は [lean-toolchain](lean-toolchain)、[lakefile.toml](lakefile.toml)、[lake-manifest.json](lake-manifest.json) で固定しています。初回の全ビルドは大規模です。メモリに合わせて `LEAN_NUM_THREADS` を設定してください。

```sh
export LEAN_NUM_THREADS=2
lake exe cache get
lake build NR15 Elementary15
lake env lean Audit15.lean
lake env lean ElementaryAudit15.lean
lake env lean NaturalLog15.lean
lake env lean Execution15.lean
lake env lean Independence15.lean
lake env lean Worked15.lean
```

依存宣言、追加の演算監査、整数参照表、Lean カーネルでの再検査までまとめて行うには、上の個別コマンドの代わりに次を実行します。キャッシュを取得済みなら `--cache` を省けます。

```sh
export LEAN_NUM_THREADS=2
bash scripts/replay15.sh --cache --kernel
```

[検証記録](VERIFICATION15.ja.md) に、各検査の対象と範囲を記載しています。主定理に必要な公理は `propext`、`Classical.choice`、`Quot.sound` の三つだけです。

## 証明を読む順序

1. [指数改善と桁ごとの処理](docs/Reduction15.ja.md) で、上位の探索、子問題、終盤の境界を確認できます。[Cost/Exponent.lean](NR15/Cost/Exponent.lean) の釣合条件 $5/2-a=1+a(\beta-1)$ は $a\beta=3/2$ と同値で、子の行指数 $\beta$ から分割の指数 $a$ が決まります。[Boot.improve](NR15/Boot/Reduce.lean) は任意の正の余裕に対して有限の反復で十分であることを証明します。
2. [中間帯の証明](docs/Middle15.ja.md) では、保留された交換、印の変更、探索をやり直す条件、期間の再初期化を一つの償却評価にまとめます。[Route.step_sound](NR15/Route/Sound.lean) と [Route.paced_step](NR15/Route/StepPace.lean) を対にして、状態遷移と計算量の対応を追えます。
3. [基本操作と費用の監査](docs/Cost15.ja.md) では行列積、掃き出し、集合処理、表の一項の遅延計算を含む課金の根拠を確認できます。[整数参照表](docs/IntegerUses15.tsv) の前半三列はコンパイル済みの宣言と照合します。後半二列は用途を調べるための注記です。
4. [オフラインの証明索引](proof-index15.html) で、階数による主定理から個別の宣言へ至る依存経路を検索できます。

Lean の主定理は体を固定した後でプログラムと定数を選びます。論文では補題 2.1、補題 2.4 と第 28.3 節で体によらず定数を選べることを示しました。また、上位帯の物理表を更新する際、論文の第 17 節ではピボットで変わらない枝の質量に固定の閾値を使います。Lean では [HighSize.lean](NR15/Root/HighSize.lean) に定義した、カウンタとともに増える閾値を使います。両言語版とも証明の後に、検証範囲と対応するソースをまとめています。

## 計算モデルと再利用

基本操作で費用を導く規則は [Exec](Elementary15/Rules.lean)、[Read](Elementary15/Recipe.lean)、[Run](Elementary15/Flow.lean) の三つです。[returns_iff](Elementary15/Exact.lean) はこれらの規則からの導出と既存の費用計算の同値を示します。[Scope15.lean](Scope15.lean) では、局所表の一項を読むプログラムと出力コピーを、局所表を使わずに実現できることも確認しています。

[NR53.Code](NR53/Machine.lean) と [NR53.Flow](NR53/DelayFlow.lean) を使います。スカラー演算と比較、添字演算、配列の一要素の読み書きからプログラムを組み立てます。例えば、[NR53/FastProduct.lean](NR53/FastProduct.lean) で行列積の費用を、[NR53/FastElimination.lean](NR53/FastElimination.lean) で消去の費用を評価します。読むときに値を構成する表には追加料金があり、[Flow.Returns.audited](NR53/InitLabReadAudit.lean) により実際に通った経路で料金が足りることを証明します。

[Route.receiptAt](NR15/Tier/NsDay.lean) は、履歴やポテンシャルの証明に使うデータを選びます。[Route.paced_march](NR15/Tier/NtDay.lean) が、実行用の入力だけを受け取るプログラムの上界を与えます。配列全体の比較、集合演算、行列積、探索を一命令として支払う規則はありません。レジスタ配置、ワード長、物理的な記憶管理、実測時間は対象外です。ここで得る成果物は Lean で検査するプログラムの存在証明です。

先行する $nr^{5/3+\varepsilon}$ 版の `NR53`、`UMP`、`OAI` の Lean ソースはそのまま再利用します。旧版の最終定理 `NR53.weighted_linear_matroid_parity` は新しい主定理の依存先に含まれません。[ProofTrace15.lean](ProofTrace15.lean) はこの点も検査します。旧版の出典と同梱ライブラリの条件は [LICENSES](LICENSES) にあります。

引用時は [CITATION.cff](CITATION.cff) を参照し、コミットまたは [証明入力一覧](checks15/proof-inputs.sha256) の SHA-256 を併記してください。
