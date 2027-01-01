# 重み付き線形マトロイドパリティに対する $\widetilde O_{F,\varepsilon}(nr^{5/3+\varepsilon}\log(W+2))$ 時間の決定性アルゴリズム

[日本語論文](paper/main-ja.pdf) · [English paper](paper/main.pdf) · [論文と Lean の対応](paper/README.md)

[前稿の定理1.1と系10.1](https://hexagonmath.org/abs/2612.13268v3) は、行が一次独立な正の寸法の入力に、本稿の記号で $O_\varepsilon(rn^{5/2+\varepsilon})$ の算術 RAM 上界を与えました。本稿は整数重みを一桁ずつ扱い、列数への依存を寸法の対数因子を除いて線形にします。前稿と同じ接続対を使い、二つのコピーには対称な費用を与えます。第3.1節にその理由を示します。

**Kazuki Matoya** · [English](README.md) · [検証記録](VERIFICATION.md) · [オフライン証明索引](proof-index.html)

このディレクトリを展開し、`proof-index.html` をブラウザで開くと、全 3,465 ファイルにわたる 40,076 件の宣言を検索できます。解説中の「第 4 版」や W、D、P、X は形式化の出発点となった原稿の節や補題を指します。

**主定理は [NR53/Main.lean](NR53/Main.lean) の `NR53.weighted_linear_matroid_parity` です。** 固定した体と任意の実数 $\varepsilon>0$ に対し、全入力で同一の決定的プログラムが停止し、最大重みの実行可能集合を返すことと、その実行時間の上界を示します。単位コスト算術・比較モデルでの主張です。

入力は $r\times n$ 行列 $A$、列の対分け、符号付き整数重み $w$ です。対の個数を $p$ とし、対番号と左右を元の列番号に送る全単射 $\pi$ で対分けを与えます。従って $n=2p$ です。$V(J)$ を対集合 $J$ に属する元の列番号の集合とします。答えは元の対番号を添字とするブール配列です。その真の要素が表す $J$ について、次の両方が成立します。

$$
\operatorname{rank}_F A[:,V(J)]=2|J|,\qquad
\forall K,\quad
\operatorname{rank}_F A[:,V(K)]=2|K|
\ \Longrightarrow\ \sum_{i\in K} w_i\le\sum_{i\in J}w_i .
$$

$L(a)=\lfloor\log_2(a+2)\rfloor$ とします。プログラムと定数 $C>0,d\in\mathbb{N}$ は入力を受け取る前に選びます。$|w_i|\le W$ なら、正の寸法に対する実行時間 $t$ は

$$
 t\le C\,n\,r^{5/3+\varepsilon} L(n+r)^d L(W).
$$

これは $\widetilde O_{F,\varepsilon}(nr^{5/3+\varepsilon}\log(W+2))$ を多重対数因子まで書いた形です。$W$ は評価用の任意の非負整数です。プログラムに $W$ は渡さず、$W$ と $n$ の間に制約を置きません。$r=0$ または $n=0$ のときは全要素が偽の既定配列を時間 $C$ 以内で返します。

- 標数 2 を含め、等号を判定できる任意の体に適用できます。Lean の定理は `[Field F] [DecidableEq F]` のみを使います。
- 従属する行、同じ値を持つ別番号の列や対、負・零・同点の重み、空集合を許します。完全な対基底の存在、一般位置、疎性や縦横比を仮定しません。
- 一意性は同じ入力で返る配列と時間の組に関するものです。最大重みの集合が複数存在しても構いません。

## 原稿の 4 行 3 対の例

[Worked.lean](NR53/Worked.lean) の `NR53.Examples.fast_example` は、二元体 $\mathbb F_2$ を含む任意の体と任意の $\varepsilon>0$ について、主定理のプログラムが返す先頭 3 ビットが `[false, true, true]` になることを示します。各対の列を任意の全単射 $\pi$ に従って配置しても、答えは元の対番号で同じです。重み 5 の対と残りの各対には、列番号が異なり値が同じ列が 1 本ずつあります。共通する値はそれぞれ $e_1$ と $e_2$ です。残りの二対を選ぶと、4 列が標準基底の並べ替えになり、重み $3+3=6$ を達成します。

このファイルが直接読み込むのは `NR53.Main` だけです。証明では、単位ベクトルの線形独立性を非零成分の行番号の単射性に帰着し、この例の 8 個の対集合について重みと単射性を判定します。最適解が一意なので、一般入力の正当性から返却値が決まります。高速プログラムのネイティブ実行は行っていません。

## 実行と時間

[Machine.lean](NR53/Machine.lean) の `Code` と [DelayFlow.lean](NR53/DelayFlow.lean) の `Flow` がコスト付き疑似コードです。体の四則演算と零判定、整数・添字の算術と比較、単一セルの読み書きを単位として、分岐、反復、再帰の費用を積み上げます。除算時には分母の零判定も数えます。配列は既定値と参照を持ち、単一セルを更新した後も旧版を参照できます。行列積、掃き出し、集合の処理、探索に対する単位時間命令はありません。

`program.Returns x y t` は同じ `program.run 0 x` の有効性、値 $y$、時間 $t$ を要求します。各表の読出し時に必要な算術を後から行う場合も、主定理に含めた `program.Audited 0 x` が費用の裏付けを与えます。[監査の説明](docs/Execution.ja.md) で実際の分岐、全反復とコピー処理をたどれます。

`weighted_parity_execution` は、列の並べ替えに要した時間 $a$、探索の時間 $s$、探索後の読出しの追加料金 $q$、出力セル数 $m$ に対し、総時間が $a+s+8+m(q+4)$ と等しいことを含みます。行数が正なら $m=p$、行数が零なら $m=0$ です。詳しくは [入出力と時間の仕様](docs/Specification.ja.md) を参照してください。

この構成では体要素を不透明なスカラーとして扱います。一括してベクトルを比較する命令や、任意の Lean 関数と料金を登録する命令はありません。[整数演算の用途一覧](docs/IntegerUses.tsv) には、整数への詰め込みに注意を要する演算と、その使用箇所の点検内容を記載しました。言語のすべてのプログラムに対して巨大整数への符号化を禁止する定理は設けていません。実メモリの管理、ビット計算量、語長、Word RAM の命令数は対象外です。

[局所表の一項の計算](NR53/OperationAudit.lean) を検証した `Chip.metered_entry` は、周囲の読取り単価が $1+q$、一項の式の料金が $b$ のとき、読取りと式の基本命令による計算の合計が $(1+q)(1+b)$ に収まることを示します。式の値の一致も同時に証明します。

[追加料金についての一般定理](NR53/ReadReserve.lean) `NR53.Flow.reserve_change` では、同じプログラムと入力で、開始時の読取りの追加料金 $q$ を $\max(k,q)$ に上げても、結果と実行の妥当性が変わらないことを示しています。元の時間を $t$ とすると変更後の時間は $t$ 以上 $(1+k)t$ 以下です。プログラムが各遅延配列に割り当てる予算は別に検査されます。[実行例](Examples.lean) では二次元配列の一つの要素を読む例について、各項に割り当てる予算 $b$ が 2 以上のときに限り実行が成立し、値 8 と時間 $14+2(1+(1+b))$ を返すことも証明しています。

## 主定理からたどる証明

1. [Main.lean](NR53/Main.lean) では `weighted_parity_layout` が対ごとの入力を、`weighted_parity_execution` が各列番号が一度ずつ現れる任意の列番号配列を扱います。[Paired.Statement.paper](NR53/TieLabPairPaper.lean) が元の列部分行列の階数と最大重みの結論を与えます。
2. [Outer.solve_explicit](NR53/TieLabOutputExplicit.lean) が $\delta=\min(\varepsilon,1/2)$ を選び、二コピーへの帰着、全桁の処理、補正、元の対への射影、出力を結びます。[桁処理の対応表](docs/Digits.ja.md) に各段階の宣言名を示します。
3. [Quiet.solved](NR53/LapwingCartSolved.lean) が中間区間の実装を与えます。[MiddleRun.provide](NR53/LapwingReturnKit.lean) で監視による分岐と `Quiet.solve_period` を結合します。これは [Quiet.run](NR53/InitLabPeriodKinQuietRun.lean) の終了記録と費用を [Quiet.settle](NR53/LapwingCartRestore.lean) に渡します。
4. 復元するデータの正しさは [Archived.restore](NR53/WideLabDischargeResult.lean)、同じデータを組み立てる操作の費用は [RestoreRun.paid](NR53/WideLabParcelPaid.lean) で与えます。[復元と計算量](docs/Restoration.ja.md) で両者の接続を説明します。
5. [FastProduct.lean](NR53/FastProduct.lean) と [FastElimination.lean](NR53/FastElimination.lean) は行列積と掃き出しを扱います。行列積の指数を外部の未証明仮説として残していません。
6. [一桁の費用と指数](docs/Bounds.ja.md) では、原稿の四つの積と Lean の費用の足し合わせ方を対応させます。上位帯・中位帯・仮想葉・下位帯を通じて $u^{20}=(u^{12})^{5/3}$ が共通の尺度になる箇所をたどれます。

## 検証手順

[論文と Lean の対応表、組版手順](paper/README.md) も収録しています。親リポジトリ [tomabou/math](https://github.com/tomabou/math) の直下からは、先に次を実行してください。

~~~sh
cd weighted-linear-matroid-parity-nr53
~~~


Lean 4.34.1 と [lakefile.toml](lakefile.toml) に固定した mathlib を使います。最初に依存パッケージを取得できる環境で、このディレクトリから次のコマンドを実行します。検証には WSL 上の Linux を使いました。初回ビルドでは多数のモジュールをコンパイルします。

```sh
lake exe cache get
lake build NR53
lake env lean Audit.lean
lake env lean AllAxioms.lean
lake env lean ProofTrace.lean
lake env lean Examples.lean
lake env leanchecker --fresh -v NR53.Main
```

- [Audit.lean](Audit.lean) は主定理の型、実行と費用の定義、主要定理の公理依存を表示します。[実際の出力](checks/axioms.txt) で確認できます。
- [AllAxioms.lean](AllAxioms.lean) は読み込んだ NR53、UMP、OAI の全宣言について依存を推移的に調べます。[検査結果](checks/all-axioms.txt) にある通り、使用した公理は `propext`、`Classical.choice`、`Quot.sound` の範囲です。NR53 ではソースの定理名と同じモジュールに登録された定理名の照合も行います。
- [ProofTrace.lean](ProofTrace.lean) は `NR53.Main` だけを対象として、主定理から同梱 3 ライブラリの宣言への参照をたどります。[検査記録](checks/trace.txt) の `distance` は、宣言の型・定義本体・証明項や帰納型の構成子・再帰子の規則をたどった最短の参照数です。計算時間や実行中の呼出し回数とは別の数値です。正方行列積と長方形行列積、掃き出し、復元、桁数の上界などへの経路が存在し、全探索版と例題は主定理に読み込まれていないことも検査します。また、整数演算の用途一覧にある参照元・参照先・モジュールを、コンパイル済みの宣言から得た 531 件と照合します。日本語の用途説明はソースを読んで点検した記録です。
- [Examples.lean](Examples.lean) は標数 2 と $\varepsilon=1/100$ での主定理および原稿の例への適用を型検査します。21 個の `#guard` では列の並べ替え、出力ループ、小規模な全探索版などを実行します。[例の表示結果](checks/examples.txt) には 4 行 3 対で重み 6 を達成する解が含まれます。高速アルゴリズムについての成果物はコスト付きプログラムの存在証明です。これをネイティブ実行ファイルに変換する機能は含めていません。
- `leanchecker --fresh` は、主定理と依存先の宣言を空の環境から Lean カーネルで再検査します。[再検査の記録](checks/kernel.txt) にコマンドと終了状態があります。この処理は通常のビルドに追加で時間がかかります。

## ファイル構成

[NR53.lean](NR53.lean) は [主定理のモジュール](NR53/Main.lean)、[読取り式の基本命令への展開](NR53/OperationAudit.lean)、[料金変更の定理](NR53/ReadReserve.lean)、[主定理の適用例](NR53/Worked.lean)、実行テスト用の [全探索版](NR53/RefCode.lean) を読み込みます。主定理と適用例は全探索版に依存しません。主定理だけを使うファイルでは `import NR53.Main` で足ります。`NR53.Flow.Target` は初めから対順の入力に対する有限体版の仕様で、同ファイルの `weighted_linear_matroid_parity_target` がその証明です。基本言語 `Code` だけに限定した旧仕様 `NR53.Target` とは名前が異なります。

[LICENSES](LICENSES) に、OAI のテンソル指数の証明と重みなし版 UMP の出典を記載しました。著者は [UMP のソース](LICENSES/UMP-ORIGIN) を本リポジトリに同梱して配布する権限を確認済みです。OAI のソースには [Apache License 2.0](LICENSES/OAI-Apache-2.0.txt) が適用されます。

[検証入力の一覧](checks/proof-inputs.sha256) に記載した 4,641 ファイルは、再検証時のファイルとバイト単位で一致します。Linux または WSL のこのプロジェクトのディレクトリで `sha256sum --check --quiet SHA256SUMS` を実行すると、解説を含む配布ファイルをビルドせずに照合できます。
