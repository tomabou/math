# 手続き本体を含む命令列と費用

[主定理](../FastLDMI/Main.lean) の第4の結論で、実行記録を `r`、展開した命令列を `l` とすると、各実行には `Instructions a test r l` を満たす有限列が存在します。どの適合する列に対しても

```lean
r.cost = (Subcalls.directSteps l).length + Subcalls.sumTimes l ∧
(∀ u ∈ l, 0 < u.ticks) ∧ l.length ≤ r.cost
```

が成り立ちます。[展開した定理文](../FastLDMI/Statement.lean) では右辺の和も明記しました。出力と元の実行記録の対は一意です。検証用の展開すべてについて列そのものが一意だという仮定は使いません。

[第3の結論と `Addressed`](Listing.md) で、各項に対応する操作と実引数を記録した列も扱います。その列から費用を決め、ここで使う命令列 `l` との対応を証明しています。

## 値を渡しながら命令を並べる

[実行記録](../FastLDMI/Execution/Full/Record.lean) は初期化、帰着、各桁の処理、復号を含みます。[局所計算の展開](Boundary.md) に続いて、[Instructions](../FastLDMI/Execution/Subcall/Operational.lean) は固定プログラムに組み込まれた手続き表を用います。列の項は [Token](../FastLDMI/Execution/Subcall/Operations.lean) の次の4通りです。

| 項 | 内容 | 費用 |
| --- | --- | --- |
| `outer` | 帰着やスケーリングの基本命令 | 1 |
| `localStep` | 局所計算の読み出しや制御など | 1 |
| `control` | サービス内部の制御、数値命令 | 1 |
| `expr q` | 値 `q.val` を返す具体的な時間モナド計算 | `q.time` |

[Code.run](../FastLDMI/Execution/Subcall/Code.lean) の引数はサービスのコード、入力、出力、命令列です。時間を与える引数はありません。`expr` は式を評価し、`decode` は成功したときの値を取り出します。`bind` は最初の式が返す値で継続を選び、保存を一回数えます。`growth` と `trials` はそれぞれ次の反復です。

* [拡張処理](../FastLDMI/Execution/Subcall/Margin.lean) では、幅を決める数値プログラムの値を読み、拡張後の結果を判定プログラムに渡します。[Pass](../FastLDMI/Execution/Subcall/Passes.lean) は観測した真偽値で終了か再試行かを決めます。[exact_run](../FastLDMI/Execution/Subcall/Prepare.lean) が初期化から最後の書き込みまで、元の実行との双方向の対応を与えます。
* [探索の試行](../FastLDMI/Execution/Subcall/Attempt.lean) では要求、[復号と探索](../FastLDMI/Execution/Subcall/Route.lean)、返答の処理を順に実行します。[制御値の更新](../FastLDMI/Execution/Subcall/Controls.lean) には前に計算した値を渡します。[Loop](../FastLDMI/Execution/Subcall/Trial.lean) と [exact_run](../FastLDMI/Execution/Subcall/Rounds.lean) が失敗した試行を含む反復全体を扱います。

## 元の手続きとの一致

[Book](../FastLDMI/Execution/Subcall/Book.lean) は、実際の寸法と固定設定に対応する [上位の3手続き](../FastLDMI/Execution/Subcall/Upper.lean)、[移動の6手続き](../FastLDMI/Execution/Subcall/Moves.lean) を格納します。データの回収と拡張準備を含め、[全11種類](../FastLDMI/Execution/Subcall/Index.lean) が元の実行の手続きと一致します。

[Translation.correct](../FastLDMI/Execution/Subcall/Code.lean) は、元の手続きが入力 $x$、出力 $y$、費用 $t$ で終了することと、同じ入力と出力を持ち、各項の費用の和が $t$ になる実行列が存在することの同値性です。[Book.translate](../FastLDMI/Execution/Subcall/Receipt.lean) は、表の同じ項と同じ引数で実行が存在すれば、出力と手続き本体の命令列が一意であることを証明します。

[Display](../FastLDMI/Execution/Subcall/Display.lean) は各命令を対応する区間に順に置き換えます。[Realize.bill](../FastLDMI/Execution/Subcall/Certificate.lean) は合計時間の一致、列の分割、外側の命令の順序の保存、各サービスの実行区間と返り値を同時に示します。呼び出しを展開した後に、元の手続きの費用をもう一度加算する箇所はありません。

## 各項が少なくとも一単位を消費する理由

[PaidPages](../FastLDMI/Execution/Subcall/PaidPages.lean) と [PaidTrials](../FastLDMI/Execution/Subcall/PaidTrials.lean) では各反復に帰納法を使います。[PaidSearch](../FastLDMI/Execution/Subcall/PaidSearch.lean) と [PaidDevice](../FastLDMI/Execution/Subcall/PaidDevice.lean) で具体的な式の先頭の演算を確認し、[PaidTable](../FastLDMI/Execution/Subcall/PaidTable.lean) と [PaidList](../FastLDMI/Execution/Subcall/PaidList.lean) で実行時に選ばれる全項に移します。[PaidTokens](../FastLDMI/Execution/Subcall/PaidTokens.lean) ではこれを局所計算の下界と合わせます。[Instructions.each_step](../FastLDMI/Execution/Subcall/PaidTrace.lean) が主定理に使う形です。

時間モナドの一項が行う処理には反復や行列演算も含まれ、その項の費用は内部の各操作の合計です。[費用の証明](Metering.md) に各実装への参照をまとめています。命令列をメモリに出力する処理はアルゴリズムに含めていません。列は同じ実行の観測を表す証明用のデータです。
