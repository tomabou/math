# 整数重み付きリニアデルタマトロイド交差の形式証明

[主定理](../FastLDMI/Main.lean) は **`FastLDMI.weighted_linear_delta_matroid_intersection`** です。Lean 4.28.0 で決定的アルゴリズムの存在、有限時間での停止、最適性と不能判定の正しさ、同じ実行の計算量上界を一つの定理で証明します。

## 入力と結論

共通の体上で、公開集合 $E$、左右の私有集合 $X_1,X_2$、各 $E \sqcup X_i$ を添字とする歪対称行列 $A_i$ と捻り集合 $T_i$、符号付き整数重み $w:E\to\mathbb Z$ を与えます。出力は

$$
\det A_i[(F \sqcup Z_i) \triangle T_i] \ne 0 \quad(i=1,2)
$$

を満たす三つ組 $F\subseteq E, Z_1\subseteq X_1, Z_2\subseteq X_2$ のうち $\sum_{e\in F} w_e$ が最大のものです。条件を満たす三つ組が存在しない場合に限り `none` を返します。負の重み、空の入力、標数二を含みます。提供資料の交代行列は $A_i^{\mathsf T}=-A_i$ を満たします。標数二で対角成分が零でない歪対称行列にも[前処理](../FastLDMI/SkewInput.lean)が適用されます。

任意の $\varepsilon>0$ に対して、プログラムと定数 $C>0$ を体、零判定、入力の寸法、行列や重みのすべてに先立って固定できます。どの入力でも、返り値と有限な実行記録の組が一意に決まります。同じ最大重みを持つ解が複数あっても、プログラムが返す解は一つです。記録から求める時間には次の上界が成り立ちます。

$$
\mathrm{time} \le C N^{5/2+\varepsilon}\log(2+W),\qquad
N=1+|E|+|X_1|+|X_2|,\qquad
W=\max(\{0\}\cup\{|w_e|:e\in E\}).
$$

| 確認したい内容 | Lean での入口 |
| --- | --- |
| 一つの主定理の全条件 | [weighted_linear_delta_matroid_intersection](../FastLDMI/Main.lean) |
| 主小行列式、対称差、符号付きの和を明記した定理 | [explicit_D25W](../FastLDMI/Statement.lean) |
| プログラムを整数リテラルの木で表し、各命令の費用の和に直接上界を与えた定理 | [written_D25W](../FastLDMI/Statement.lean) |
| 呼び出しの返り値と費用を発行順に記録した実行 | [answered_D25W](../FastLDMI/Statement.lean) と [子手続きの停止性](Gate.md) |
| 平坦な命令列、基本操作数、手続きの実費、部分列の厳密な下界 | [unit_cost_D25W](../FastLDMI/Statement.lean) と [費用和の導出](ServiceFees.md) |
| 検索の準備と解決も展開した疑似コードの費用和と最適性 | [instructions_D25W](../FastLDMI/Statement.lean) と [実引数と費用](ServiceSteps.md) |
| 試行と価格更新の内部を展開した命令列に対する費用と最適性 | [replayed_D25W](../FastLDMI/Statement.lean) と [実行の比較](Movement.md) |
| 任意の有限集合を与えられた配列添字で扱う場合 | [named_intersection](../FastLDMI/Named.lean) と [添字の対応](Labels.md) |
| 各桁のコマンド前後の価格を入力の寸法と最大重みから抑える定理 | [input_bound](../FastLDMI/MassBounds.lean) と [価格の範囲](MassBounds.md) |
| 重みの大きさ、最適性、不能性の定義 | [IntegerInput と IntegerSpec](../FastLDMI/Integer.lean) |

## 検証するには

Elan、Git と Bash を用意し、アーカイブを展開したディレクトリで次を実行します。初回は依存ライブラリを取得します。プロジェクトは多数の補題を含みます。初回ビルドには長い時間と十分なディスク容量が必要です。

```sh
lake build +FastLDMI
lake env lean -j1 -DautoImplicit=false Audit.lean
```

Lean から主定理を参照する最小の例です。

```lean
import FastLDMI

#check FastLDMI.weighted_linear_delta_matroid_intersection
#check FastLDMI.explicit_D25W
#check FastLDMI.written_D25W
#check FastLDMI.replayed_D25W
#check FastLDMI.instructions_D25W
#check FastLDMI.unit_cost_D25W
#check FastLDMI.answered_D25W
#print axioms FastLDMI.weighted_linear_delta_matroid_intersection
```

全補題、費用式の補助検査、カーネルによる再検査をまとめて行うには、同じ場所で次を実行します。

```sh
bash verify.sh --cache --fresh
```

[verify.sh](../verify.sh) は配布ファイルの SHA-256、固定した外部ライブラリ、[主定理](../FastLDMI/Main.lean) と [補助証明の集合](../FastLDMI/ProofChecks.lean) を検証します。`--cache` は mathlib のビルド済みファイルの取得に、`--fresh` は `leanchecker` による再検査に使います。取得済みの環境では `--cache` を省けます。スレッド数を減らすときは `LEAN_NUM_THREADS=1` を指定します。

[Audit.lean](../Audit.lean) は主定理、実行規則、費用の定義と主要な公理依存関係を出力します。[Checks.lean](../Checks.lean) は読み込んだ証明が依存する公理を Lean 標準の `propext`、`Classical.choice`、`Quot.sound` に限定して検査します。[CostAudit.lean](../CostAudit.lean) は費用の計上漏れにつながる特定の式を検出する補助スクリプトです。[OperandAudit.lean](../OperandAudit.lean) は参照やスカラー演算の実引数と補助証明を照合します。[PairAudit.lean](../PairAudit.lean) は値を使った計算の費用が合計に現れるかを検査し、個別に証明した箇所を照合します。[GuardAudit.lean](../GuardAudit.lean) は部分手続きの呼び出し箇所と主定理の依存関係を照合します。

18の入口で行う補助検査の内容は、[費用式](CostExtension.md)、[実引数](OperandExtension.md)、[返り値と費用の照合](PairExtension.md) で説明しています。補助検査の成功は主定理の仮定には入りません。

## 結果と費用を同じ実行から得る仕組み

計算モデルは算術演算と比較を単位費用とする高水準の疑似コードです。体の四則演算と零判定、重み・双対変数のスカラー演算と比較、添字演算、配列一要素の読出しと書込みを数えます。整数演算には乗算と二で割った商を含みます。偶奇判定はこの商と加減算・比較で実装します。[操作別の費用](Metering.md)には、分岐やループ制御、引渡しなどの計上も記しています。ベクトル全体の比較や巨大整数への情報の詰め込みは基本操作に含めていません。

| 証明の段階 | 確認できること |
| --- | --- |
| [入力からの実行](Execution.md) | `Evaluates` は入力から出力と有限の記録を得ます。`Executes a test J s t` は出力が $s$ で記録の費用が $t$ になることと同値です。 |
| [要求と応答](Console.md) | 各要求に対する処理が実際の引数と応答を決めます。[Matoya 氏の帰着の整数実行](MatoyaReplay.md) に置き換えても出力と総費用が一致します。 |
| [命令列への展開](Subcalls.md) | [局所処理](Locals.md) と[各呼出しの本体](Wires.md)から、基本操作の個数と時間モナドの各計算の費用を取り出します。その和は実行時間と等しくなります。 |
| [費用の集計](Roster.md) | 命令列を呼出し順に分割し、制御と各手続きの費用を別々に集計します。両方を足した結果が元の記録と一致します。 |
| [探索中の手続き呼出し](Gate.md) | 探索の各引数に対して子手続きの有限実行を、探索用の表の作成では子の応答列の一意性と費用和を証明します。[小さい問題への再帰](Recursive.md) でも命令と費用を照合します。 |
| [基本操作と手続き](ServiceFees.md) | スカラー操作数と、全手続きの返した費用の総和を取ります。平坦な列から操作を一つでも取り除くと費用は減ります。 |
| [検索の実引数](Query.md) と [正確な二等分](HalfAudit.md) | 探索で使う固定費と、除算が必要になる実引数を証明で確かめます。 |
| [配列の未使用領域](GaleRows.md) | 局所探索の未使用領域には任意の値が残っていてよいことを証明します。 |
| [行列演算](LiveMM.md) と [使用する表](LiveTables.md) | 実際に選ばれた表について、スタック、残数の検査、体の零判定を組み合わせた手続きが同じ値と費用を与えます。 |
| [集計](Harvest.md)、[印の更新](Marked.md)、[検索](Demand.md) | 呼び出しの引数を含む命令列から応答と料金を導きます。 |
| [呼び出しの順序と料金](ServiceSteps.md) | 初期設定の出現位置、各反復の準備と解決、各フレームの応答と料金を一つの実行から得ます。 |
| [辞書の実費と失効額](RefundSession.md) | 関連する一連の辞書操作について、予約した費用を実費と残額に分けます。 |
| [試行と更新の操作](Movement.md) | 制御と各手続きの返り値を保ったまま、配列の走査や分岐を細かく記述します。個々の費用が増えないことと、元の時間との差を命令ごとに証明します。 |
| [キャッシュ](Stored.md) | 手続きに渡す保存値を、有限の表と生成元の記録で表します。表の列数は入力の寸法だけで決まります。 |
| [スカラー記録](Recording.md) | 各命令について一つの費用を先頭から順に照合します。どの位置で分割しても対応する費用列の分割は一意です。どの費用を一つ除いても和は厳密に減少します。 |

記録は証明で実行を観測したものです。実行中に記録を読み戻したり、証明で使うデータの等式を一括判定して分岐したりする処理はありません。高速行列積の[係数表と基本操作による実装](Tables.md)は主定理の `CheckedTables.Installed` に含まれます。

[実行規則](../FastLDMI/Execution/Full/Record.lean) と [費用の不変条件](../FastLDMI/Execution/Full/Bill.lean) は別に定義しています。`l.Accounted J` は、実際の操作列を集計した費用と各段の時計の一致、各呼び出しの出所、[全26種類の局所計算の命令列への展開](Boundary.md)、[帰着中の整数の大きさ](Reduction.md)、スケーリング整数の大きさや二等分の正確さを保証します。

### 複合操作の証明

* [実行記録と停止性](Execution.md)、[命令列の費用](Subcalls.md)、[実引数からの費用の復元](Listing.md) で、初期設定から結果の復号までの実行と、主定理の証明への接続をたどれます。
* [費用の検証箇所](Metering.md) では基本操作、配列と集合、[配列の更新](Updates.md)、[有限長の表](Rows.md)、[手続き呼び出し](Calls.md)、[値と費用の対応](Pairing.md) を扱います。
* [内部手続きの定義域](Inner.md) では、局所探索や行列計算で使う各引数の条件と有限実行を調べます。
* [部分手続きの有限実行](PartialCalls.md) では、停止領域の外での応答を任意に変えても、有限の設定と上界定数を共通にできることを示します。
* [体演算への展開](Field.md)、[零除算の処理](StrictScalars.md) と [高速行列積](../FastLDMI/MM/README.md)、[行列演算のループ](MatrixLoops.md) では、帰着、行列積、消去、ピボット変換を扱います。
* [探索](SearchSteps.md)、[動的なキューと行走査](QueuePeak.md)、[辞書の償却費用](Directory.md)、[疎・密の切り替え](TIER.md) では、候補を調べる順序と各段の費用を扱います。
* [数値命令](Numbers.md)、[制御値の範囲](Control.md)、[整数スケーリング](DigitSteps.md)、[二等分と偶奇](Parity.md)、[各桁の内部実行](CallTree.md) では、制御値の計算と符号付き整数の処理を扱います。
* [アルゴリズムの解説](MAIN.md) と [Matoya 氏の成果の利用範囲](MATOYA.md) に証明の分担と各実装への参照があります。

プログラムは $\varepsilon$ ごとの有限な制御値と係数表を持ちます。その存在を古典論理で示しています。$\varepsilon$ から係数表を探索する時間、ビット計算量、Lean 自身の実行時間は評価対象外です。

[行列の二つの端点の表](BlockFrame.md) と [探索用の行の絞り込み](TrimRows.md) では、読み出される行と要素、書き込む順序、総費用を検査できます。[辞書の再構築](Refund.md) では、実費と残高の変化、および使い切らなかった額を区別して合算します。

### 個々の費用を調べる補助証明

[返り値の受け渡し](Reuse.md)、[整数演算](ScalarMachine.md)、[残余計算の判定](ResidualTests.md)、[手続き間の費用](GlobalCharges.md)、[ブロッキング](../FastLDMI/BlockingPayments.lean)、[探索の内部処理](TrailWorker.md)、[探索の反復](TrailPass.md)、[区間処理](WindowSteps.md)、[固定した更新コード](ClosedCapsule.md)、[更新手続きの受け渡し](ClosedActions.md)、[価格更新](ClosedPricing.md)、[保存行列と専用の作業領域](CellOrigin.md) も `FastLDMI.ProofChecks` から検査できます。

[行列の私有コピーと費用](PrivateBatch.md)、[逆表を使う二つの出力手続き](Emission.md)、[価格表の実際の参照](TagSteps.md)、[整数重みと双対価格の履歴](PriceHistory.md) の補足証明を `FastLDMI.ProofChecks` から参照できます。また、[各段階の価格と移動幅](PriceWitness.md)、[キャッシュの表の列数](FiniteCargo.md)、[更新時に保存した行の参照先](SheetLease.md)、[命令間での引き継ぎ](Carry.md) を検査します。

さらに、[キャッシュ編集の費用](MutableLease.md)を、数値処理の応答と組にして照合します。

## 参照した研究

提供された `ldmi-research.zip` 内の定理案 D25W と関連補題を参照しました。Kazuki Matoya の [Weighted Linear Delta-Matroid Intersection in Lean](https://github.com/tomabou/WeightedLDMI/tree/4bf4af0f4c5ce31640b2c1701b77401517dd2573) を固定リビジョンで取り込み、問題の定義、帰着、コードの実行意味論などを利用しています。高速行列積に使った行列指数の形式証明の出所と移植内容は [LICENSES/OAI-ORIGIN](../LICENSES/OAI-ORIGIN) に記載しています。
