# 実引数から実行費用を復元する

[主定理](../FastLDMI/Main.lean) の第3項は、出力 $s$ と時間 $t$ を任意に固定して

```lean
Executes a test J s t ↔
  ∃ q, Operates a test J s q ∧ t = operationCount a test q
```

を示します。左辺は元の計時付き疑似コードです。右辺の [Operates](../FastLDMI/Execution/Listing/Equivalence.lean) は、入力 $J$ から $s$ を返す有限の実行記録と、その記録から生成した命令列 $q$ の対応を要求します。費用の総和、上界、最適性はいずれもこの実行規則の条件に含まれません。

## 命令の種類

[Instruction](../FastLDMI/Execution/Listing/Instruction.lean) の各命令は次の情報を持ちます。計上したい時間を指定する欄はありません。

| 形式 | 記録する情報 | `ticks` |
| --- | --- | --- |
| `outer` | 外側の基本操作 | 1 |
| `line (.unit …)` | 局所計算の基本操作 | 1 |
| `line (.method g)` | [局所手続き](Boundary.md) と実引数 | `(Boundary.run p g).time` |
| `control` | 手続き内部の制御操作 | 1 |
| `service z u` | [手続きの識別子](../FastLDMI/Execution/Listing/Label.lean) とその型に合う実引数 | `((atLabel b z).body.act u).2.time` |

`operationCount` はこの関数を各命令に適用して和を取ります。表 `b` はアルゴリズム、体の演算と零判定、寸法で決まります。引数には作成済みの表や、使う際に費用を数える手続きへの参照も含まれます。表の構築や反復処理は対応する疑似コードの演算として数えます。[局所費用の定理](Metering.md) と [表の読み書き](Updates.md) も参照してください。

## 同じ操作、入力、出力を確認する

[Slot.Exec](../FastLDMI/Execution/Listing/Argument.lean) は、手続き、入力、返り値の三つが実際の呼び出しと一致し、指定した引数列に従って本体を実行できることを要求します。照合に使う `Application` は請求時間を持ちません。`Slot.Exec.unique` は一つの呼び出しと同じ識別子に対する引数列の一意性を、`Slot.Exec.exact_time` はその列からの費用の復元を証明します。

* [本体の記述](../FastLDMI/Execution/Listing/Operand.lean) は、単位操作と実引数の受け渡しを区別します。[逐次合成](../FastLDMI/Execution/Listing/Prefix.lean) で中間結果を次の入力にします。
* [ページ展開](../FastLDMI/Execution/Listing/PageRecord.lean) と [再試行](../FastLDMI/Execution/Listing/Batch.lean) は、実際の終了判定と各反復の結果を使って列を復元します。[要求と応答](../FastLDMI/Execution/Listing/DemandRecord.lean) では内部呼び出しも同じ構造で扱います。
* [コンパイル](../FastLDMI/Execution/Listing/Compile.lean) と [識別子の照合](../FastLDMI/Execution/Listing/Lookup.lean) は全11種類の手続きに適用されます。[全体の射影](../FastLDMI/Execution/Listing/Stream.lean) により、各操作を [手続き内部の命令列](Subcalls.md) に変換したものが元の展開と一致します。逆向きにも引数列を復元できます。

## 計上の単位と順序

第4項の [Addressed](../FastLDMI/Execution/Listing/Public.lean) は各実行について引数付き命令列の存在を与え、条件を満たすすべての列について次を証明します。

1. 実行記録の費用は各命令の費用の和に一致し、どの命令も正の費用を持ちます。
2. [Invoice](../FastLDMI/Execution/Listing/Invoice.lean) の `ordered` は内部命令の列を区間に分けます。実行の呼び出し列に対し、`List.Forall₂` で先頭から一つずつ、同じ入出力を実行する同じ費用の区間を対応させます。繰り返し現れる同じ呼び出しも各回ごとに数えます。
3. 内部命令だけの費用は各呼び出しの費用の和です。これに外側の費用だけを加えて総費用になります。

[Listing.recorded](../FastLDMI/Execution/Listing/Transfer.lean) は上記の対応を、出力と実行記録の対の一意性、正当性、停止性、計算量上界と結合します。定理で一意性を要求する対象は出力と元の実行記録の対です。

[証明用データを消去した場合](ListingErase.md) についても、各命令の費用列、合計、実行関係が保たれることを確認できます。
