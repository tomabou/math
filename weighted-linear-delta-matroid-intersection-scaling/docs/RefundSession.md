# 探索全体での辞書の実費と失効額

`import FastLDMI.RefundSession` で読み込める補足定理。
[辞書 1 個の精算](Refund.md) を、途中停止・再開を繰り返す探索と最後の再生に適用する。

## 実行との対応

`FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions` の
[report と complete](../FastLDMI/Audit/RefundSession/Public.lean) は、
任意の `Hardware.Session` の入力、出力、計算時間で成り立つ。記録の採取用に
任意の作業領域を固定する。記録付き実行 `Report` が一意に存在することと
元の実行の成立は同値。元の数値計算の結果とその費用 `b` も同一である。

* [traceRun](../FastLDMI/Audit/RefundSession/Tour.lean) は、実際の
  `Hardware.run` の各層で最初の伝達と子層の返答を参照する。
  再開する場合に両方の返却状態を引き継ぐ。
  [Paid.compose](../FastLDMI/Audit/RefundSession/Chain.lean) は
  同じ辞書の前後の要求列だけを連結し、境目の残高を相殺する。
* [viewer](../FastLDMI/Audit/RefundSession/Wire.lean) では、各段の
  `sensor` と `desk` の辞書を区別する。残高が常に 0 の機器で
  辞書用の課金は発生しない。
* [trial_ok](../FastLDMI/Audit/RefundSession/Probe.lean) は実際の初期化を含む
  1 試行の時計に一致する。[probes_ok](../FastLDMI/Audit/RefundSession/Decision.lean)
  は二分探索と採用位置での再試行をすべて数える。
  [Playback](../FastLDMI/Audit/RefundSession/Playback.lean) は、保持した応答を
  読む最後の再生履歴から記録を作る。各試行と再生は独立した辞書で始まる。

## 公開入力での結論

[Online.refunds](../FastLDMI/Audit/RefundSession/Swift.lean) の名前空間は
`FastLDMI.Blocking.Tree.BandInput.Swift`。
`Online` が成立し、構成・復号器が `Builds`、`Restores` を満たすとする。
[Face.DirectoryReport](../FastLDMI/Audit/RefundSession/PublicFace.lean) は
公開された対角、マスク、ラベルと数値計算窓口を用いる。
[FullReport](../FastLDMI/Audit/RefundSession/Online.lean) で設置、構成、復号と
付帯費用を合わせる。段数を $L$、結果の `request.record` の長さを $R$ とする。

* 辞書の初期化回数は $2L(R+1)$。
* 制御側の請求総額 `p.cost` は、辞書以外の既存費用 `t.other` と
  辞書の全イベント数および失効額 `t.expired` の和に等しい。
  各辞書のイベント数には初期化も含む。数値計算分は別の応答 `m` にそのまま残る。
* 失効額が正になる必要十分条件は、$L>1$ かつ、いずれか 1 個の辞書で
  初期化からの更新回数が $L$ 以上になること。複数の辞書の更新回数は合算しない。

辞書内の実行順は保つ。イベント列は辞書ごとにまとめて長さを合算するので、
異なる辞書をまたいだ割り込み順を表すものではない。
`other` は元の実行から辞書以外の費用を足し上げる。
この補題が基本操作の列まで展開する範囲は辞書である。
