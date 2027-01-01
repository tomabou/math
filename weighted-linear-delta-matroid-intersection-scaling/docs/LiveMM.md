# 行列演算でスタックとカウンタを併用する

[FastLDMI.LiveMM](../FastLDMI/LiveMM.lean) は、行列積、掃き出し、主ピボット変換の実行を同じ高水準手順で記述します。公開名は `FastLDMI.Audit.LiveMM` 以下です。既存の `MM.Realizes` を [checked](../FastLDMI/Audit/LiveMM/Bounds.lean) に渡すと、固定した係数表のまま、各手順の返り値、変換費を含む下限、上界を得ます。

## 入力寸法によって変わる箇所

* [Product](../FastLDMI/Audit/LiveMM/Product.lean) の `multiply` は [Dimensions.build](../FastLDMI/MM/Stack.lean) で作った寸法のスタックを渡します。`climb` は先頭のタグを見て、葉なら単一の積を、節なら固定した双線形公式の各項に対して子の計算を実行します。子の返り値を保存してから出力を組み立てます。
* [Solve](../FastLDMI/Audit/LiveMM/Solve.lean) の `solve` は、葉で [terminal](../FastLDMI/Audit/LiveMM/Terminal.lean) を実行します。節では左上、右上、左下、右下の順で [phase](../FastLDMI/Audit/LiveMM/Phase.lean) を実行します。各段階で残差を更新します。式中の積、子の出力を使う積の両方が `multiply` に進みます。
* 局所命令 [operate](../FastLDMI/Audit/LiveMM/Operate.lean) と `localRun` に渡すのは、その位置の決まった式です。入力の高さに応じて異なるプログラム木の生成は不要です。`Program.power` と `Schur.recursive` は元の費用と照合する証明で使います。寸法の型添字に現れるべき乗を実行時に求める必要もありません。
* 配列の作成と総和では [down](../FastLDMI/Audit/MatrixLoops/Counter.lean) を使います。残数の検査と減算、成分の計算、書込みまたは加算を繰り返し、終端の検査を含めます。入力の長さと格納済みのフレームから使える寸法は [headers](../FastLDMI/Audit/LiveMM/Headers.lean) と [FieldCheck.installed](../FastLDMI/Audit/Field/Launch.lean) で確認できます。

## 同じ操作を二度使っていないか

積の `tipAt` と `step` は最初の3単位で参照、タグ読み出し、分岐を行います。掃き出しでも `tested` の3単位をフレームの射影から取り出します。葉では判別済みの先頭に `tipIndex` を使います。節では四つの子の呼出しのうち一つで判別済みのフレームの `old` を使い、他の三つではそれぞれ `tested old` を使います。

スカラーの逆数には別に4単位を使います。直前の値をそのまま渡し、元の `Op.invert` の3単位と直前の接続の1単位を使って、零判定と分岐を含む `if z a then 0 else 1 / a` を実行します。零で割る経路はありません。[invert_eq](../FastLDMI/Audit/LiveMM/Terminal.lean) がこの費用を示します。一般の局所式でも [wired](../FastLDMI/Audit/Field/Link.lean) が該当する接続を識別します。[checkedRead_exact](../FastLDMI/Audit/LiveMM/Headers.lean) は範囲検査付き読出しについて、格納済みの長さの取得、比較、分岐、読出しまたは既定値の受渡しを含めます。

## 呼出しを置き換える

各等式は一回の呼出しの `MM.Result` 全体で成立します。呼出し元の次の分岐、他の引数と受渡し、費用の加算をそのまま保てます。

| 等式 | 元の呼出し |
| --- | --- |
| [multiply_exact と bank_exact](../FastLDMI/Audit/LiveMM/Product.lean) | `MM.Seed.run` と `MM.Bank.run` |
| [panels_exact](../FastLDMI/Audit/LiveMM/Panels.lean) | 縦長の積 `TimeSplit.run` |
| [generalized_exact と eliminate_exact](../FastLDMI/Audit/LiveMM/Entry.lean) | `MM.Schur.generalized` と `MM.Schur.eliminate` |
| [principal_exact](../FastLDMI/Audit/LiveMM/Principal.lean) | `MM.Schur.principal` |
| [compressed_exact](../FastLDMI/Audit/LiveMM/Compact.lean) | `MM.Schur.compressed` |

後ろ三行では一引数の零判定の正しさを使います。一致自体には、積のサイズの上限や係数表の恒等式を仮定しません。積の数学的正しさと費用の上界の適用には `Checked` 各節のサイズ条件を使います。特に `thin` の内側の長さは $\lceil N^{1/2}\rceil$ 以下です。

[family](../FastLDMI/Audit/LiveMM/Family.lean) は正の $\varepsilon$ ごとに、体と入力寸法に依存しない一組の有限な整数表を与えます。`dispatch` では選択手続きが返した添字でその表を読みます。係数を体に移す操作は各積の実行に含みます。ブロックごとの支払いは `panels_paid`、再帰内の変換回数と圧縮後の二回の選択の内訳は [MatrixLoops.md](MatrixLoops.md) で確認できます。

この照合は入力配列の参照を受け取った時点から始まります。呼出し元の配列作成費は [Metering.md](Metering.md) の対象です。実行手順の単位は本証明の演算、比較、配列アクセス、制御等の高水準操作です。
