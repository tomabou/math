# 帰着・行列積・掃き出しの基本操作

[FieldAudit.lean](../FastLDMI/FieldAudit.lean) からまとめて読み込めます。補題の名前空間は `FastLDMI.Audit.FieldCheck` です。[主定理](../FastLDMI/Main.lean) の実行で使う手続きを調べ、以下の箇所で、返り値と計算時間を保った展開を証明しました。ここでの配列は添字から単一の値または参照を読む高水準の配列です。

## Matoya 氏の帰着とその前後の処理

対象は [front と back](../FastLDMI/Reduction.lean)、および [prepare と finish](../FastLDMI/ReductionPrices.lean) の四つです。前者では Matoya 氏の `LDMI.Compile.transform` と `LDMI.Compile.answer` を使い、後者で符号付き対問題への変換と復元を行います。詳細な出典は [MATOYA.md](MATOYA.md) にあります。

* [fromTest_exec](../FastLDMI/Audit/Field/Primitive.lean) は `LDMI.compatible` を使い、体の判定を入力の一引数零判定に置き換えてもイベント列全体が同一であることを示します。一般の二元の等号が必要なら `equal_by_zero` により減算と零判定で判定できます。[directly_iff](../FastLDMI/Audit/Field/Installed.lean) は二重の帰着にこの置換を行った実行と、公開手続きの `Envelope.Family.Exec` が同じ解と同じ時間を与えることを示します。
* [fixed](../FastLDMI/Audit/Field/Fixed.lean) によれば、四つの命令木は体や寸法によって変わりません。未選択の分岐も木に含まれます。[stages](../FastLDMI/Audit/Field/Discrete.lean) は、四つの各実行に重みの半減も体の逆元計算も出現しないことを示します。重みの零、加減算、比較は `signed` により分母が 1 の有理数と整数で一致します。この範囲には後続の桁処理や掃き出しを含めません。
* [affine](../FastLDMI/Audit/Field/Affine.lean) は全ループの上限を元の三寸法から得る証明です。左右の補助添字を一つずつ増やす分は [header](../FastLDMI/Audit/Field/Lengths.lean) の定数項に吸収できます。定数項は 936 以下です。寸法三つの読み出しと係数倍、三つの加算で、[unshift](../FastLDMI/Audit/Field/Lengths.lean) は元の九イベントと値の両方を再現します。
* [Address.compare](../FastLDMI/Audit/Field/Address.lean) は添字の等号を二つのオフセットの比較で判定します。集合への所属判定は格納されたビット一つの読み出しです。[Address.table と Address.stale](../FastLDMI/Audit/Field/Table.lean) は格納先に任意の値が残っていても、一セルずつ連続書き込みした結果と時間が `LDMI.Code.tab` に一致することを示します。
* 直和添字の分岐では、左の区間幅とオフセットを比較します。[matched](../FastLDMI/Audit/Field/Matched.lean) は全分岐で直前に省ける一時コピーがあることを確認します。[Offset.dispatch_ok](../FastLDMI/Audit/Field/Dispatch.lean) はこの一単位で比較を行い、続く二単位で分岐と局所添字の取得を行う実装です。左区間ではコピー、右区間では減算で [局所添字を求めます](../FastLDMI/Audit/Field/Offset.lean)。

## 行列演算

[MatrixAudit.lean](../FastLDMI/MatrixAudit.lean) の係数表、寸法を保持するスタック、再帰、セル書き込みの照合を補います。[MatrixLoops](MatrixLoops.md) では再帰呼び出しの各段でカウンタによる実装と時計が一致し、整数係数を体の元へ変換する費用を含むことを示しています。実行上の入口は `MM.Seed.run`、`MM.Bank.run` と `MM.Schur` の `eliminate`、`principal`、`compressed` です。

* [full_ok](../FastLDMI/Audit/Field/Products.lean) が検査するのは実際の積プログラムの構文です。添字分解の基数と係数表の長さは固定された値に限られます。寸法はこれらの値、入力の行数・列数・内側の長さ、および各再帰段のスタックに保存した寸法から得ます。[checked_exact](../FastLDMI/Audit/Field/Clip.lean) は境界付き読み出しで、長さの読み出し、比較、分岐、セルの取得または既定値のコピーの四操作を数えます。
* [stack_limit](../FastLDMI/Audit/Field/Sizes.lean) はスタック中の各長さを固定次数の多項式で抑えます。[table_sizes](../FastLDMI/Audit/Field/Thresholds.lean) と [grid_sizes](../FastLDMI/Audit/Field/Grid.lean) は積の種類を選ぶ際のべき乗としきい値積にも多項式上界を与えます。指数の選択には固定表の長さを使います。体の元や重みをこれらの整数に符号化する操作はありません。
* [execute_exact](../FastLDMI/Audit/Field/Agree.lean) は零判定を使う演算を [明示した命令](../FastLDMI/Audit/Field/Four.lean) に展開します。非零判定は零判定と返ったビットの比較で二単位です。逆元は定数 1、零判定、分岐、零の出力または除算で四単位です。直前の一時値を直接渡すため、これらは元の転送を含めた費用に一致します。この実装を許す条件は [命令ごとに検査](../FastLDMI/Audit/Field/Link.lean) します。
* [eliminate_exact と principal_exact](../FastLDMI/Audit/Field/Launch.lean) は一般化逆行列と行・列の選択、主部分行列の正則性判定と主ピボット変換を含む実行についての等式です。[Counter.run_exact](../FastLDMI/Audit/Field/Compact.lean) は圧縮した主部分行列を使う実行でも同じ対応を証明します。選択された添字は [カウンタを減らしながら](../FastLDMI/Audit/Field/Counter.lean) 順番に読み、実際の個数を以後のループ長とします。

## 検査範囲

以上は指定した各プログラムに対する個別の精密化です。別の呼び出し元が渡す入力配列の作成費用や、解の最適性、全体の漸近評価は [実行費用の検証箇所](Metering.md) と主定理を参照してください。

[Control.lean](../FastLDMI/Audit/Field/Control.lean) の最後の定義的等式では [Matoya 氏の LDMI.Uniform](https://github.com/tomabou/WeightedLDMI/blob/4bf4af0f4c5ce31640b2c1701b77401517dd2573/LDMI/Uniform.lean) と同じ方法で `Eq.refl` の証明項を作ります。大きな式を二度簡約する負荷を避けるためです。等式は変数を残した状態で Lean のカーネルが検査します。閉じた木の真偽値検査にもカーネルによる簡約を用います。

## 追加の照合

[Terms.lean](../FastLDMI/Audit/Field/Terms.lean) は候補の比較における体の等号を減算と零判定に展開し、候補列を調べて印を付ける処理の値と費用まで一致させます。[Relay.md](Relay.md) では、三列の選択処理中の除算に先立つ零判定を扱います。

直和の添字をタグで扱う主定理に加えて、外側の帰着で一次元の添字を使うための準備費用も調べました。[AxisInventory.complete](../FastLDMI/AxisInventory/Complete.lean) は、四つの帰着プログラムの各右側挿入と各分岐で、左側の幅が [16個のスカラーの表](../FastLDMI/AxisInventory/Widths.lean) にあることを示します。[AxisInventory.width_budget](../FastLDMI/AxisSetup.lean) は、この表の準備259と制御の移動1を追加した上でも、同じ漸近評価が成り立つことを示します。
