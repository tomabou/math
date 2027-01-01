# 森の読み出しと計測

[FastLDMI.Audit.Harvest.Spec](../FastLDMI/Audit/Harvest/Spec.lean) の名前空間は `FastLDMI.Audit.HarvestTrace` です。
`execute v r m X` は二つの軸、出力の幅、入力ストアから、値と基本操作列を一緒に返します。
入力にチャートや展開順のリスト、実行時間は含みません。

* `run_exact` は全ストアについて、返り値が [Harvest.Code.run](../FastLDMI/Canopy/Main.lean) の `val` に、列の長さが同じ計算の `time` に一致することを示します。幅の不足で `none` を返す枝も含みます。
* `task_iff` は成功時の実行関係と照合します。`spec` では元の `Space`、交代行列、森の不変条件の下で、チャートを表す値の返却と $2400(n+1)^2(h+1)$ の上界を導きます。
* [FastLDMI.HarvestAudit](../FastLDMI/HarvestAudit.lean) の `Roster.harvest_table` と `Roster.harvest_action` は、実際の手続き表で選ばれる `.harvest` の値の型、計算本体、`slotFee` を照合します。

## 操作列の作り方

[Replay](../FastLDMI/Audit/Harvest/Core.lean) は、基本操作列を持つ評価とその評価に関する等式からなります。
`link` の継続には先の評価が返した値を渡し、間に一つの格納を記録します。
既定の大きさのレコードを作る場合、この格納先を出力の対応する欄と兼ねられます。
最後に読むレコード参照は、すでに値や配列参照を格納した欄をまとめたものです。
マスクはビット配列、行列は行の参照を持つ配列として読みます。
列の連結は観測を表し、実行する疑似コードが履歴全体を毎回コピーすることはありません。

| 処理 | 値と費用の照合箇所 |
| --- | --- |
| 入れ子のストアから展開順を求める | [Unroll](../FastLDMI/Audit/Harvest/Unroll.lean) と [Tape](../FastLDMI/Audit/Harvest/Tape.lean) は最上位の分岐の探索、子の三配列、保存する係数行、リストの先頭への追加を順に実行します。各分岐の展開では [runMicro](../FastLDMI/Execution/Steps/Micro.lean) で固定長のレコードを読みます。 |
| 動的な長さを得る | [copy と resume](../FastLDMI/Audit/Harvest/Vector.lean) がリストを一度前からたどって連続位置へ書き、そのカーソルと配列を返します。空でも終端判定があります。後続の幅判定には得られたカーソルを渡します。 |
| 頂点、色、親と長さ | [Locate](../FastLDMI/Audit/Harvest/Locate.lean) は一要素ずつ候補を読み、[Diagram](../FastLDMI/Audit/Harvest/Diagram.lean) と [Build](../FastLDMI/Audit/Harvest/Build.lean) は各表を順に生成します。[Color](../FastLDMI/Audit/Harvest/Color.lean) の深さの偶奇にはマスクを走査した件数を使います。 |
| 行列の復元 | [Track](../FastLDMI/Audit/Harvest/Track.lean) は時点ごとに新しい行を作り、[History](../FastLDMI/Audit/Harvest/History.lean) がその参照を格納します。[Contacts](../FastLDMI/Audit/Harvest/Contacts.lean) の各成分で、所有者や過去の位置を調べる場合は [Search](../FastLDMI/Audit/Harvest/Search.lean) と [Lookup](../FastLDMI/Audit/Harvest/Lookup.lean) が実際に試した候補の分だけ記録します。 |
| 出力 | [Expand](../FastLDMI/Audit/Harvest/Expand.lean) で価格、各種対応表、行列をまとめ、[Run](../FastLDMI/Audit/Harvest/Run.lean) が出力可能な場合にだけこれらの構築を呼び出します。 |

[tab と mask](../FastLDMI/Audit/Harvest/Array.lean) は [array_exact](../FastLDMI/Execution/Steps/Array.lean) の空の表に対する反復ごとの書込みを使い、[roll](../FastLDMI/Audit/Harvest/Roll.lean) は後続部分が返した値を結合の引数にします。[Branch](../FastLDMI/Audit/Harvest/Branch.lean) は選んだ側の列だけを記録します。

## 保存した行列を参照する場合

ここでの `cell` は行と成分の二段の参照で、全体で7単位です。
保存側が複数の節点から共通の表を参照する実装を選ぶ場合の内訳は [CellOrigin](CellOrigin.md) にあります。
とくに [Covers.fetch](../FastLDMI/Audit/CellOrigin/Exposure.lean) は、過去のイベントに由来する表を選ぶ枝で、発行済みの二参照の記録と共通の表から同じ値を読み、選択に費やす35単位とその読出しの合計を元の時計の範囲に収めます。
この実装ではラベルの判定などが読出しの一部になるので、二つの表現の読出し命令の種類まで同一であるという仮定は使いません。
