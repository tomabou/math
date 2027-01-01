# 体の商、単一セルの参照、零判定

[FastLDMI.StrictScalars](../FastLDMI/StrictScalars.lean) に、主手続きの部分プログラムを値と費用の両方で照合する補題をまとめました。Lean の体では `x / 0 = 0` です。この規約の実装では、分母を調べ、零なら定数 0 を返します。実際に除算を行うのは分母が非零の分岐に限られます。

[Columns.divide](../FastLDMI/Execution/Relay/Quotient.lean) は二つの読出し、零判定、分岐、除算または零の出力、復帰の六操作です。`LDMI.ZeroOracle z` は任意の体の元 `a` について `z a = true ↔ a = 0` を表します。`Columns.guarded` が実際の除数の非零性を保証し、`divide_eq` が零を含めた両分岐の値と費用を保証します。

## 探索中の三角系

[Gliding.SafeRow.obtainRow_eq](../FastLDMI/Audit/StrictScalars/Point.lean) では、表の参照先を求め、三つの照会を行い、二つの時刻から係数を選び、積と差から分子を計算します。局所操作は商の六操作を含めて64単位で、これに各照会が実際に返した費用を加算します。`denominator` は `SpanRun.InForce`、`Motor.Probes`、`Point.due` の下で三つ目の照会の返す分母が非零であることも証明します。

[write_eq](../FastLDMI/Audit/StrictScalars/Write.lean) は更新した行を次の反復に渡す処理、[schedule_eq](../FastLDMI/Audit/StrictScalars/Alarm.lean) はその行を使って時刻を選ぶ処理まで、元の `Result` と一致させます。`exact_half` は `Flow` を満たし、両方の速度が −1 の場合に、時刻の和を 2 で正確に割れることを示します。

## ほかの分母と配列操作

以下の補題は `FastLDMI.Audit.StrictScalars` にあります。

| 補題 | 対象と照合範囲 |
| --- | --- |
| [compare_ok, read_ok, bit_ok, put_ok](../FastLDMI/Audit/StrictScalars/Primitive.lean) | 軸上の添字を既に格納されたオフセットで表します。比較、読出し、ビット参照、一セルの書込みを元の `Pulse` と照合します。書き込んだ位置以外は軸外も含めて不変です。 |
| [zero_ok, same_ok, reciprocal_ok](../FastLDMI/Audit/StrictScalars/Primitive.lean) | 体の等号は二つの読出し、減算、零判定の四操作です。逆元は零判定後に必要なら 1 を非零の元で割ります。 |
| [Ballot.run_eq](../FastLDMI/Audit/StrictScalars/Vote.lean) | DNS の多数決の各要素に商と差の零判定を含めて25操作を使います。低次数で深さが一致する場合も、商を含めて32操作に収まります。両方を格納済みの件数を使う探索に接続します。 |
| [Cull.parse_eq](../FastLDMI/Audit/StrictScalars/Parse.lean) | 再帰的に式を読み取るとき、終端の混合係数を取り出し、符号を反転して分母を調べます。終端の費用は12です。 |
| [Cull.tables_eq](../FastLDMI/Audit/StrictScalars/Tables.lean) | 各位置でマスク三つと代表の添字を読み、残すかどうかを決めます。通常の行で16、代表元に対する商を格納する行で32の費用を使います。表の走査を含む出力と費用が一致します。 |
| [Dual.run_eq](../FastLDMI/Audit/StrictScalars/Dual.lean) | 前段のマスク処理を `mask_eq` で照合します。続く `Part.dual` は商に三操作を割き、得た係数を式と行の双方で再利用します。行更新と活性判定は `Steps.runMicro` で走査します。`quotient_legal` が除算イベントに非零の除数を保証します。 |
| [Patch.push_eq, extend_eq](../FastLDMI/Audit/StrictScalars/Patch.lean) | いずれの軸の列挙でも、二列を取得し、更新列を参照してから、逆元と二つのマスクビットを格納します。元の `Pack.push` と `DTree.Buffer.push` の費用と一致します。 |
| [Normal.row_eq, adaptive_eq](../FastLDMI/Audit/StrictScalars/Normalize.lean) | 行の正規化で逆元と積を一つの商にまとめます。`Adapt.normalize` の六操作のセルでも、二つの成分の参照と分母の零判定を含めて一致します。 |

この照合は各部分プログラムへの局所的な置換を扱います。軸の準備や照会先の内部など、呼出し元・呼出し先に分かれている費用は元の実行に従います。補題は抽象的な `Pulse` を任意に組み立てた場合の安全性まで主張しません。関連する基本演算の照合は [Field.md](Field.md) と [Relay.md](Relay.md) にあります。
