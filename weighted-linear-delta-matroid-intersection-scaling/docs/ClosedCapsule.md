# パケットの行列更新をデータとして保存する

[FastLDMI.ClosedCapsule](../FastLDMI/ClosedCapsule.lean) の名前空間は `FastLDMI.ClosedCapsule` です。[元の定義](../FastLDMI/Window/Session/Seal.lean) の `Session.Capsule` は行列から計時付きの行列を返す関数です。ここでは記録を作る側と、それを使う側の両方を、同じ時間でデータを受け渡す手続きとして実装します。

[advance_fin](../FastLDMI/ClosedCapsule/Finite.lean) は実際の有限軸について、データを渡す実装を呼ぶタスクと元の `Gliding.Convoy.advance` の等式です。入力、出力、時間はすべて元と同じです。サイトの更新には [WindowSteps](WindowSteps.md) と同じ降順カウンタを使います。`checked` はその実行列との照合です。一般の軸についても [advance_eq](../FastLDMI/ClosedCapsule/Advance.lean) が成り立ちます。[individual_eq](../FastLDMI/ClosedCapsule/Packet.lean) は見積りを行う `Gliding.Ship.individual` についての等式です。

## 保存されるもの

[Program](../FastLDMI/ClosedCapsule/Program.lean) の形は固定です。

* 前後のそれぞれの `Orient` は、先行する更新の有無を表す `Lead` と、後続する記録列を保持します。先行する更新があれば、その記録列も保持します。
* 中央の `Middle` は、記録列、グループを引く列、係数の列を保持します。
* `Saved` はこの `Program` と、生成時に選んだバッチ幅を保持します。幅が正であることの証明は実行時には不要です。

記録列 `Tape` は [Slot](../FastLDMI/Window/Queue/Payload.lean) のリストを並べたものです。一個のスロットは、中心の添字、マスク、行参照、向きのビットからなります。手続きや費用を指定する欄はありません。マスクと各列は元のモデルの配列参照です。係数体と行列積の設定 `β` は実行する側の設定を使います。

[Source](../FastLDMI/ClosedCapsule/Source.lean) の `headLink_eq` は、セッションを閉じるときに現在の記録と既存の履歴を6操作でつなぎます。`walk_eq` と `build_eq` は再帰中、実際に得た記録か恒等操作のタグをそのまま渡します。`direction_eq` はその結果と最後の記録を束ねます。[Motion](../FastLDMI/ClosedCapsule/Motion.lean) の `finish_eq` は、確定時のグループと係数を記録とともに保存します。`short_eq` と `long_eq` の各分岐を通って、`travel_eq` は幅の選択、表、移動量、保存データに加えて準備の合計時間まで `Epoch.travel` と照合します。

## 使用時の費用

[Interpreter](../FastLDMI/ClosedCapsule/Interpreter.lean) の `compute` は入力行列を受け、各手続きで結果とその時間を一度に得ます。`compute_eq` が元の関数の返り値と時間を、`compute_trace` が動作列との一致を示します。動作列は検査用で、`compute` で構築する必要はありません。

* `replay_eq` では、記録を再帰の帰りに処理し、直前の結果を次の [Queue.execute](../FastLDMI/Window/Queue/Execute.lean) に渡します。記録を保存したときのバッチ幅を使います。
* `run_order` は各記録列の逆順にすべてのバッチを一度ずつ実行し、二つの向きの変更の間に [Carry.right](../FastLDMI/Window/Carry/Material.lean) の係数更新を一度挟むことを、実際のスロットと列を含めて示します。各回の行列と引数が `Command` に入り、各呼出しの時間と局所時間を足します。
* [castBlock_eq](../FastLDMI/ClosedCapsule/Block.lean) はタイルごとに書き出した行列を `compute` に渡し、表作成時間、当該実行の時間、局所10操作を合計します。`fill_eq`、`matrix_eq`、`weld_eq` の順に表全体に接続します。したがって同じプログラムを複数回使うと各回の費用が加算されます。
* [Packet](../FastLDMI/ClosedCapsule/Packet.lean) の `launch_eq`、`ask_eq`、`book_eq` はデータをパケットとして保存します。見積りの `sample_eq` では移動量だけを調べ、適用はありません。[sequence_eq](../FastLDMI/ClosedCapsule/Advance.lean) は更新するパケットだけを開き、返された表を次へ引き継ぎます。

`interpret`、`denote`、`expose`、`exposeAll` は保存データと元の関数型との数学的な対応です。実行中に全パケットを関数に変換する手順はありません。局所の定数費用のうちデータの保存に使う操作は元の定数の内訳です。残りの制御と表作成には元と同じ手続きを使います。
