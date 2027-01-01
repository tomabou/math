# 探索の反復と比較命令の順序

[FastLDMI.TrailPass](../FastLDMI/TrailPass.lean) を読み込むと、以下の定理が `FastLDMI.TrailPass` で使えます。[machine_iff](../FastLDMI/TrailPass/Actual.lean) は、元の [Cull.machine](../FastLDMI/Arms/TJ/Cull/Main.lean) が入力 `q` に対して結果 `x` と時間 `n` を返すことと、`generate h o q x l` を満たす命令列 `l` が存在して `time o l = n` となることの同値です。`h` は体のゼロ判定が正しいことの証明です。`standard_machine` ではもとの体の等値判定を用います。`deterministic` は返答と経過時間の一意性、`bound` は元の `Serves` にある定数300000を保ちます。

[Runs](../FastLDMI/TrailPass/Runs.lean) の入力には時間が含まれません。局所命令は一つずつ数え、比較の命令にはもとの `Dag.Op.cost` を使います。トレースは計時のための観測で、分岐条件や次に渡す値を得るために読み返すことはありません。元の `A ⊆ L` は呼出し元の不変条件として引き継ぎます。

1. [enter](../FastLDMI/TrailPass/Frame.lean) は端点のリストと記録のリストを同時に進めます。一方だけが終端なら実行はありません。
2. [ProbeLog](../FastLDMI/TrailPass/Probe.lean) が現在の位置での比較を記録します。[Narrow と DuelLog](../FastLDMI/TrailPass/Compare.lean) は各 `enter` の直後に実際の子の命令列を挿入します。子が二つある分岐では最初の返答を次に渡します。比較の返答から使う値は更新後の生存集合と色です。
3. [descend](../FastLDMI/TrailPass/Frame.lean) は入力リストから読んだ記録を [TrailWorker](TrailWorker.md) に渡します。得た自由集合を次の反復に渡し、色と返答を復帰時まで保存します。
4. [resume と combined](../FastLDMI/TrailPass/Frame.lean) は再帰結果を受け取り、採用されたラベルを二度のリスト走査でつなぎ、係数と自由集合を一度の表走査で書き込みます。比較と採点と結合の呼出しを除く操作数は、順に12、14、4です。`step_time` がその合計を元の `Pay.overhead` と照合します。
5. 両方のリストが終端なら [stop_exact](../FastLDMI/TrailPass/Frame.lean) が、二つの終端判定、固定モードの引数の受け渡し、表を作る呼出し、返答の転記までの時間を照合します。

比較の内部は原実装と同じ `Dag.Part.ops` と `Dag.Op.cost` の粒度を用います。この箇所での追加証明は命令の実行順序と費用の対応が対象です。探索の採点にある局所命令をさらに分解した証明は [TrailSteps](TrailSteps.md) にあります。
