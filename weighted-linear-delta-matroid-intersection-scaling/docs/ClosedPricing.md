# 価格更新の記録と実際のコントローラ

[FastLDMI.ClosedPricing](../FastLDMI/ClosedPricing.lean) は [ClosedActions](ClosedActions.md) で作った区間ごとの記録を、価格更新の二つの呼出し元と再帰の各段で使います。名前空間は `FastLDMI.ClosedPricing` です。

[controller_eq と recursive_eq](../FastLDMI/ClosedPricing/Controller.lean) は、それぞれ [Program.controller](../FastLDMI/Global/Join/Machine.lean) と [Hardware.controller](../FastLDMI/Global/Concrete/Source.lean) が組み立てる実行環境全体の等式です。左辺の `build` は、同じ行列演算、次数、寸法に対応する設定、装置を受け取り、記録を用いる `pricer` を組み込みます。両側で解法の設定、上位・下位手続き、閾値は一致します。新しい手続きを元の実行に代入でき、時間の上乗せはありません。

## 価格更新の呼出し経路

[pricer_eq](../FastLDMI/ClosedPricing/Pricer.lean) の左辺は `Tiny.price` に `edit` を渡します。行列演算の設定を `G` とすると、右辺は `Readings.pricer cfg (Gliding.Weak.program G.menu) (External.patch G 4)` です。左辺では区間の変換を表すデータを作り、同じ設定の `G.menu` で適用します。小領域の更新には両辺とも `External.patch G 4` を使います。

1. `run_eq` は `Readings.issue` が渡す実際の表と履歴を使います。`copy_eq` と `sweep_eq` は列の複製、初期行列の作成、作業記録の確保、各添字での処理を含む等式です。
2. [initial_eq と balance_eq](../FastLDMI/ClosedPricing/Solve.lean) は最初のグループを作ります。表の生成のほかに二つの参照の読取り、領域の確保、二つの書込み、呼出しと引継ぎを計上します。`solve_eq` は実際の深さについて帰納し、子から戻った値をそのまま次の段に渡します。
3. [Targets](../FastLDMI/ClosedPricing/Targets.lean) の `restore_eq` は通常の価格更新、`contact_eq` はグループ間の移動を含む価格更新に接続します。`payAll_eq` は三つのリストの処理を順に引き継ぎます。
4. [Fresh](../FastLDMI/ClosedPricing/Fresh.lean) の `contactCall_eq` は価格更新とその直後の `WeakPrice.combine` を一続きにします。中間の三つの参照をレジスタで引き渡し、最後に新しい表と作業記録を確保します。`fused_cost` では両軸の変換、追加行列の変換、全セルの生成に要した時間に局所26操作を足します。これには一時退避、変更しない項目の読取り、二つの記録の全7項目の書込みも入ります。

## 区間の分岐と局所操作

[Route](../FastLDMI/ClosedPricing/Route.lean) の `Op` は単位操作と、実引数を持つ向きの変更および中央の更新からなります。後二者は [ClosedCapsule](ClosedCapsule.md) の `passSide` と `passMiddle` を呼びます。どの命令にも時間を指定する欄はありません。

* `frame_local` では区間ごとに参照、タグと分岐、保存された幅とプログラム、三つのブロックの参照、制御の移行を計10操作とします。区間が一つでもタグと分岐を含みます。
* `walk_local` は連結回数を `j` として、局所操作の総数が `10 + 15*j` になることを示します。継続時には次の区間の10操作のほか、区間への参照と行列への参照の受渡し、ループへの移行の5操作が入ります。
* `actual_pair` は両方の色の命令列の間にも1操作を挟み、元の合成動作と値と総時間が一致することを示します。命令列の生成はこの照合のためであり、実行時には各区間を直接処理します。

[Stores](../FastLDMI/ClosedPricing/Stores.lean) の `loadStore_eq`、`unloadStore_eq`、`classify_eq` は、上記手続きが利用する既存の操作に対する局所的な等式です。表は四つの参照を持つ固定長の記録として扱います。分割の結果は内側の二組と外側の一組を順に確保し、計六つの参照を書きます。ここでの確保と読書きは主定理と同じ抽象機械での操作です。
