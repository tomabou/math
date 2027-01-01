# Matoya 氏の帰着を整数スロットで実行する

[FastLDMI.MatoyaReplay](../FastLDMI/MatoyaReplay.lean) が、四つの帰着プログラムを実際の整数演算と添字付きの読出し・書込みに対応付ける証明をまとめています。名前空間は `FastLDMI.Audit.Matoya` です。

- [integer_replay](../FastLDMI/MatoyaReplay.lean) は任意の正の ε に対して同じ有限パラメータをすべての入力に使う実行の存在、一意性、正当性、所要時間を述べます。出力が不能のときにも適用できます。
- [evaluation](../FastLDMI/Audit/Matoya/Public.lean) は、主定理に現れる個々の `Evaluates` に対し、同じ答と同じ費用をもつ詳細な実行が一意に対応することを示します。[execution](../FastLDMI/Audit/Matoya/Public.lean) は、すべての出力・時間について `Executes` との同値性を示します。
- [Driver](../FastLDMI/Audit/Matoya/Driver.lean) は前処理、定数一の準備、対の問題の作成、スケーリング、対の復号、元の問題への復元を順に実行します。格納した結果の取り出し先まで構文で定まります。スケーリングの実行は主定理と同じ `Whole.reservedScript` です。

## 帰着の仮定と上下の受け渡し

固定した [WeightedLDMI](https://github.com/tomabou/WeightedLDMI/tree/4bf4af0f4c5ce31640b2c1701b77401517dd2573) から使う構成と証明は [MATOYA.md](MATOYA.md) にあります。[Interface](../FastLDMI/Audit/Matoya/Interface.lean) では次の条件を実行の結果について証明します。

| 段階 | 実行と確認内容 |
|---|---|
| [front](../FastLDMI/Reduction.lean) | 公開入力の二つの歪対称行列を、私有添字を左右に一つずつ追加した交代行列へ変換します。標数二で対角が非零の入力も含みます。この出力が Matoya 氏の `Input.Good` を満たし、`LDMI.Compile.transform` の結果が `Reduction.problem` に一致します。 |
| [prepare](../FastLDMI/ReductionPrices.lean) | `Problem.Good`、対の費用の整数性と一致、必須部分の偶数性を満たします。保存したフレームと計算した費用・寸法を使い、最適化に渡す行列が交代行列で、全対選択が実行可能、任意部分の対角ブロックが零であることを確認します。 |
| [finish](../FastLDMI/ReductionPrices.lean) | 保存したフレームと実際の出力ビットを使います。出力ビットからのマスク作成にも全ラベルの走査を課金します。 |
| [back](../FastLDMI/Reduction.lean) | 保存した拡張入力と `finish` の結果に `LDMI.Compile.answer` を適用し、追加した添字を除いた公開集合と左右の証人、または不能を返します。 |

`Interface.transfer` は、実行に現れたその整数問題の最適性から Matoya 氏の `Problem.Spec` と元の整数問題の仕様を導く局所補題です。`integer_replay` の仮定には、中間問題が解けているという約束も入力の交代性の約束もありません。元の入力に仮定する行列条件は歪対称性です。

## 整数の意味と処理

[Step](../FastLDMI/Audit/Matoya/Scalar.lean) の重み算術は整数の零、加算、減算、比較です。[fire](../FastLDMI/Audit/Matoya/Atom.lean) はこれらのオペランドとして実際の整数を記録します。入力と出力の数学的な意味を Matoya 氏の型に対応付けるため、判定の前提には整数から有理数への埋め込みがあります。これらの等式は仕様上の対応です。実行中に分子や分母を取り出す演算はありません。表現体上の零判定は外から与えられた一引数の関数を使います。

[Views](../FastLDMI/Audit/Matoya/Views.lean) の二つの受け渡し型の費用表はともに整数配列です。最適化に渡す行列、整数の寸法、整数重みは準備段階の結果そのものです。[Driver.erase](../FastLDMI/Audit/Matoya/Agreement.lean) では、従来の `Whole.payload` の分子を取る記述がこれらのスロットを変更しないことを使って両実行の一致を証明します。各算術命令の入力と出力の大きさは [Reduction.md](Reduction.md) の上限を満たします。これは [restore](../FastLDMI/Audit/Matoya/Restore.lean) の証明で使われ、実行中に上限検査を追加しません。

## 配列と長さ

- [four_headers](../FastLDMI/Audit/Matoya/Offsets.lean) は未選択の分岐を含む四つの命令木で、拡張に伴う定数項の補正を使う箇所が固定であることを示します。[measure](../FastLDMI/Audit/Matoya/Header.lean) は三つの元の寸法の読出し、三つの定数倍、三つの加算を行います。長さ零でもこの九操作とループの開始・終了判定があります。
- [Fill と Fold](../FastLDMI/Audit/Matoya/Cursor.lean) の制御は整数カウンタで行います。表の作成は一回の本体の後に一要素だけを上書きします。書込み先には任意の古い値が残っていてよく、事前の一括初期化は不要です。走査では前の本体が返した値を次の本体へ渡します。有限添字の列は [元の実行との対応](../FastLDMI/Audit/Matoya/EraseLoop.lean) を証明するときに現れます。
- [Access](../FastLDMI/Audit/Matoya/Access.lean) は作成した表への読出しと、集合を表すビット参照が元の記憶域の指定位置に対応することを示します。マスクとレコードの型の付け替えは入力ビット・格納済みフィールドを保ちます。添字の等号は二つのオフセットで判定します。任意の配列どうしの比較命令はありません。タグ付き添字とそのオフセットの対応については [Field.md](Field.md) も参照してください。

## 操作数

四段階の [Report](../FastLDMI/Audit/Matoya/Scalar.lean) は、返り値とその計算に使った単位操作列を同時に確定します。元のイベント列へ射影すると順序と記憶量の欄まで一致します。操作列は時間を観測するための数学的な記録です。

[Driver.clock](../FastLDMI/Audit/Matoya/Driver.lean) の本体費用は、四つの操作列の長さ、実際のスケーリング実行の費用、二つの接続部の各七操作、定数一を渡す五操作の和です。接続部ごとの七操作は二つの射影、二つの書込み、三つの移動です。全体はこれに設置時の手順の長さを一度加えます。記録の一意性は [Run.unique](../FastLDMI/Audit/Matoya/Deterministic.lean) と [Driver.unique](../FastLDMI/Audit/Matoya/Driver.lean) で、固定されたプログラムと入力に対して各段階のオペランドまで一意であることを示しています。

