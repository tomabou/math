# 符号付き整数と走査の添字

[CounterAudit.lean](../FastLDMI/CounterAudit.lean) は [単位費用モデル](Metering.md) での個別の置換補題を集めています。名前空間は `FastLDMI.CounterAudit` です。値と費用の両方の一致を示すので、これらの走査を採用しても元の計時式を使えます。主定理の実行記録そのものには変更を加えていません。

## 双対価格から時間を求める処理

[Slots](../FastLDMI/CounterAudit/Slots.lean) の `retag_value` は、非負と確認した一個の整数を自然数として読むとき、保持する数値が変わらないことを示します。負なら零を返す `clip` は4単位、絶対値を取る `magnitude` は6単位、符号付き整数を二で割ってから `clip` を行う `half` は7単位です。`pulseNat_ok` は [Pulse.toNat](../FastLDMI/Pulse/Scalar.lean) の分岐ごとの費用に一致します。[Blocking](../FastLDMI/CounterAudit/Blocking.lean) の `leaf`、`wire`、`layers_ok`、`shell_ok` は、疎な命令、層の残り時間、領域を調べるループへの変換を扱います。

| 補題 | 確認する値と費用 |
| --- | --- |
| [`total_ok`, `cap_ok`](../FastLDMI/CounterAudit/Totals.lean) | 重みと桁から得た差の4倍、または双対価格一個を読み、絶対値を順次加算します。`total_bound` は各値の絶対値が `m` 以下ならリスト長の `m` 倍で和を抑えます。 |
| [`seek_ok`, `advance_bound`](../FastLDMI/CounterAudit/Seek.lean) | 試行上限 `k` と軸長 `n` を別々に比較します。探索を続けるときは残り回数を一つ減らし、試行値を倍にします。その値は `2*n` と `2*k` の両方で抑えられます。 |
| [`window_bound`, `travel_ok`](../FastLDMI/CounterAudit/Travel.lean) | 時間 `u` を符号付きのまま `n+1` と比較します。平方根の探索に渡す幅は常に `n+1` 以下です。長い試行の側には元の `u` を渡します。 |
| [`search_ok`, `probe_bound`](../FastLDMI/CounterAudit/Root.lean) | 平方の比較、分岐と一つ前の添字を求める操作を含みます。幅が `n+1` 以下なら平方は `(n+1)²` 以下、探索は `4+12*(n+1)` 単位以下です。 |
| [`compute_ok`](../FastLDMI/CounterAudit/Common.lean), [`estimate_ok`](../FastLDMI/CounterAudit/Individual.lean) | それぞれ `Gliding.Ruler.compute` と `Gliding.Ship.estimate` に以上の置換を適用します。試行要求の倍化と返答の二等分、個別試行で返答がない場合を含みます。 |

[`score_ok`](../FastLDMI/CounterAudit/Score.lean) は [`TS2.Current.score`](../FastLDMI/TS2/Current/Limit.lean) で双対価格を絶対値に直し、符号付きの和に戻す箇所です。隣接する二つの型変換を合わせた費用の中で、価格の符号を判定して減算できます。各要素の読出しから符号付きの絶対値までが11単位です。

試行に使う値自体が軸長以下であるという仮定はありません。軸長から決める反復回数と、重みや価格から得る整数の値を区別しています。

## リストの長さと走査

[`sweep_ok`](../FastLDMI/CounterAudit/Sweep.lean) は `Pulse.steps` と、前向きのカウンタを使う実行を照合します。各命令本体に加え一回につき9単位、最後の判定に3単位を計上します。[Cache](../FastLDMI/CounterAudit/Cache.lean) の `tags_ok`、`recover_ok`、`recombine_ok` は実際の帯域表と二種類の復元への適用です。ベクトルの長さを複数回使う `Feed.pass` は既存の [`sizedPass_eq`](../FastLDMI/Execution/Headers/Feed.lean) が扱います。

以下の補題は部分名前空間 `Sizes` にあります。

1. [Rows](../FastLDMI/CounterAudit/Rows.lean) の `Sized` はリスト先頭と長さを保持します。最初は各成分を長さ一で作り、併合は二つの長さを一回加算します。`view`、`pack`、[`encode`](../FastLDMI/CounterAudit/Prepare.lean) は証明中の対応付けです。実際の準備は `prepare` が行い、[分割時](../FastLDMI/CounterAudit/Parts.lean) に子の幅も得ます。
2. [`collect_ok`](../FastLDMI/CounterAudit/Collect.lean) は左の回答の長さを使って右の残量を決めます。[`threshold_ok`](../FastLDMI/CounterAudit/Threshold.lean) では隣接表の作成と同時に全体の個数を数え、その値を二種類の探索と幅優先探索に渡します。[`command_reserved` と `run_ok`](../FastLDMI/CounterAudit/Run.lean) は継続する全分岐の共通費用からカウンタの判定と減算に5単位を割り当てます。[`wave_ok`](../FastLDMI/CounterAudit/Wave.lean) は次の層に移るときの加算も扱います。
3. [`divideAt_ok`](../FastLDMI/CounterAudit/Children.lean) は左右のリストを生成しながら個数を数えて比較します。[葉の判定](../FastLDMI/CounterAudit/Short.lean) は先頭から最大三つのタグを読みます。[`fresh_iff`](../FastLDMI/CounterAudit/Return.lean) は元の `Arms.DNS.Fresh` と、これらを使った [`Survey`](../FastLDMI/CounterAudit/Physical.lean) の実行を同じ経過時間で双方向に結びます。`l = order d s` は入力として保持している行リストについての条件です。
4. [`positions_ok`](../FastLDMI/CounterAudit/Positions.lean) は行の配列化と同時に最終位置を返します。[`direct_iff`](../FastLDMI/CounterAudit/Direct.lean) は `Survey` が呼ぶ [`PourRows`](../FastLDMI/Audit/Sites/Pour.lean) 内の `InspectRows` を、得られた幅を使う [`InspectAt`](../FastLDMI/CounterAudit/Inspection.lean) に置き換えます。幅は [宛先の境界判定](../FastLDMI/CounterAudit/Frame.lean)、[三つの表の作成](../FastLDMI/CounterAudit/Tables.lean)、[局所軸の準備](../FastLDMI/CounterAudit/Indices.lean) で共用します。各表は [降順の書き込み](../FastLDMI/Audit/MatrixLoops/Counter.lean) を使います。

補題は記載した各処理の返り値と総費用を照合します。既存の子手続きや残りの固定費用は元の定義を引き継ぎます。操作リストは費用を見るための記録で、後続の制御は返り値を使います。整数のビット計算量や実機上のメモリ配置についての主張は含みません。
