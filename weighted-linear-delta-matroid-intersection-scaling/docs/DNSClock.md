# DNS の再帰呼出しと計時

[FastLDMI.DNSClock](../FastLDMI/DNSClock.lean) の同名の名前空間に、セグメント木の更新・問合せ・探索を費用引数なしで実行する定義があります。データには [CounterAudit.Sizes](Counters.md) の保存済みの長さと子の幅を使います。

| 元の計時箇所 | 返り値から計算する実装 |
| --- | --- |
| [Seg.repair](../FastLDMI/Arms/DNS/Disable.lean) | [disable](../FastLDMI/DNSClock/Query.lean) は更新した子の木を `repair` に渡します。左なら位置を維持し、右なら左幅を引きます。子の時間、親の表を作り直す時間、分岐と添字処理を呼出し元で合計します。 |
| [Seg.standby](../FastLDMI/Arms/DNS/Query.lean) | [collect](../FastLDMI/DNSClock/Query.lean) は残量がゼロなら11単位で空の回答を返します。既知の組かどうか調べた分岐では、判定時間をその場で足します。 |
| [Seg.finish](../FastLDMI/Arms/DNS/Query.lean) | 左の回答の個数を読んで残量を計算し、右の問合せに渡します。[finish](../FastLDMI/DNSClock/Query.lean) は二つの回答のデータだけを受け取ります。残量計算の5単位と末尾処理の43単位は元の固定費48単位に対応します。[paste](../FastLDMI/CounterAudit/Parts.lean) が連結と同時に個数を更新します。`finish_head` により、連結結果を記録する箇所ではリストの空・非空タグだけでも値・時間は同じです。 |
| [Search.run](../FastLDMI/Arms/DNS/Attempt.lean) | [command](../FastLDMI/DNSClock/Command.lean) が返す `Action` は終了結果か次状態です。`cast` は収縮を実行したときの時間を返します。[run](../FastLDMI/DNSClock/Run.lean) は次状態と減らしたカウンタを再帰に渡します。`counter` と `run_eq` は各命令の時間の中にカウンタ処理の5単位が含まれることを確認します。 |

[high_run と low_run](../FastLDMI/DNSClock/Run.lean) は両方の探索を具体化します。外部から任意の比較手続きや費用を渡す必要はありません。[exact_collect、exact_disable、command_ok、cast_ok、exact_run](../FastLDMI/DNSClock/Survey.lean) は元の観測値と費用の対応です。`seen` は旧表現と比較するための写像です。各状態の付加情報を除く `withoutSizes` も証明内でのみ使います。

[cut_ok](../FastLDMI/DNSClock/Run.lean) は隣接表作成、両探索、倍増、分割、削除までを同一の費用で結びます。[fresh_iff](../FastLDMI/DNSClock/Survey.lean) は各分割を置き換えた再帰全体と元の `Arms.DNS.Fresh` が同一の出力列と時間を与えることを双方向に示します。ここで `l = order d s` は保持された行リストの条件です。変更対象外の子手続きの計時は元のものを使います。
