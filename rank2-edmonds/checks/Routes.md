# Paths from the main theorem / 主定理からの参照経路

[Overview](../README.md) · [日本語概要](../README.ja.md) · [Reading guide](../GUIDE.md) · [Checks](../VERIFY.md)

Each link opens the declaration at its source line. Follow the **parent** column back to `Rank2.compiled`. Every edge is a direct reference in a declaration's kernel type or body, including references through definitions and types. One shortest path was chosen for each target in the two bundled libraries. There may be many others. The selected links below use the implicit namespace `Rank2.` except for `OAI.…`, which abbreviates `OAI.LinearAlgebra.MatrixExponent.Integral.`.

各リンクは宣言のある行を開きます。親を順にたどると `Rank2.compiled` に戻ります。各段は宣言の型または本体からの直接参照です。定義や型を介する参照も含むため、各節の証明を学ぶ順序については[案内](../DETAILS.ja.md)も参照してください。`Rank2.` を省略し、`OAI.LinearAlgebra.MatrixExponent.Integral.` を `OAI.…` と略記しています。

## Statement and outputs / 主定理と出力

| Depth | Declaration / 宣言 | Parent / 親 |
|---:|---|---|
| 0 | [`compiled`](../Rank2/Compiled.lean#L24) | — |
| 1 | [`UniformResult.Statement`](../Rank2/UniformResult/Statement.lean#L23) | [`compiled`](../Rank2/Compiled.lean#L24) |
| 1 | [`Complete.Binary`](../Rank2/Complete/Binary.lean#L14) | [`compiled`](../Rank2/Compiled.lean#L24) |
| 1 | [`Resize.fastTime`](../Rank2/Resize/Fast.lean#L31) | [`compiled`](../Rank2/Compiled.lean#L24) |
| 2 | [`Pencil.rank`](../Rank2/Pencil.lean#L72) | [`UniformResult.Statement`](../Rank2/UniformResult/Statement.lean#L23) |
| 2 | [`Pencil.Solution`](../Rank2/Complete/Support.lean#L10) | [`UniformResult.Statement`](../Rank2/UniformResult/Statement.lean#L23) |
| 2 | [`Complete.Lengths`](../Rank2/Complete/Lengths.lean#L17) | [`Complete.Binary`](../Rank2/Complete/Binary.lean#L14) |

## One execution, bounds and recovery / 同一実行の保証と復元

| Depth | Declaration / 宣言 | Parent / 親 |
|---:|---|---|
| 1 | [`Device.Image.complete`](../Rank2/Device/Main/Proof.lean#L20) | [`compiled`](../Rank2/Compiled.lean#L24) |
| 2 | [`Complete.binary`](../Rank2/Complete/Binary.lean#L22) | [`Device.Image.complete`](../Rank2/Device/Main/Proof.lean#L20) |
| 2 | [`UniformResult.cost`](../Rank2/UniformResult/Strict.lean#L18) | [`Device.Image.complete`](../Rank2/Device/Main/Proof.lean#L20) |
| 2 | [`Device.Image.sound`](../Rank2/Device/File/Load.lean#L47) | [`Device.Image.complete`](../Rank2/Device/Main/Proof.lean#L20) |
| 3 | [`Device.Valid.works`](../Rank2/Device/Main/Build.lean#L32) | [`Device.Image.sound`](../Rank2/Device/File/Load.lean#L47) |
| 4 | [`UniformResult.stable`](../Rank2/UniformResult/Main.lean#L23) | [`Device.Valid.works`](../Rank2/Device/Main/Build.lean#L32) |
| 4 | [`UniformResult.statement`](../Rank2/UniformResult/Statement.lean#L38) | [`Device.Valid.works`](../Rank2/Device/Main/Build.lean#L32) |
| 4 | [`Device.verified`](../Rank2/Device/Main/Price.lean#L24) | [`Device.Valid.works`](../Rank2/Device/Main/Build.lean#L32) |
| 5 | [`Pencil.First.solution`](../Rank2/Complete/Support.lean#L26) | [`UniformResult.statement`](../Rank2/UniformResult/Statement.lean#L38) |
| 5 | [`Device.price`](../Rank2/Device/Main/Price.lean#L12) | [`Device.verified`](../Rank2/Device/Main/Price.lean#L24) |
| 6 | [`OnlineExtension.Kernel.solves`](../Rank2/OnlineExtension/Kernel.lean#L40) | [`Device.price`](../Rank2/Device/Main/Price.lean#L12) |
| 7 | [`OnlineExtension.supplied`](../Rank2/OnlineExtension/Supply.lean#L72) | [`OnlineExtension.Kernel.solves`](../Rank2/OnlineExtension/Kernel.lean#L40) |
| 8 | [`Assembly.answer_ok`](../Rank2/Assembly/Launch.lean#L78) | [`OnlineExtension.supplied`](../Rank2/OnlineExtension/Supply.lean#L72) |
| 9 | [`Assembly.deletions`](../Rank2/Assembly/Delete.lean#L67) | [`Assembly.answer_ok`](../Rank2/Assembly/Launch.lean#L78) |

## Construction of the searches / 探索の構成

| Depth | Declaration / 宣言 | Parent / 親 |
|---:|---|---|
| 1 | [`Device.Image.exists_for`](../Rank2/Device/File/Load.lean#L50) | [`compiled`](../Rank2/Compiled.lean#L24) |
| 2 | [`Device.source`](../Rank2/Device/Main/Build.lean#L27) | [`Device.Image.exists_for`](../Rank2/Device/File/Load.lean#L50) |
| 3 | [`Device.pair`](../Rank2/Device/Main/Pair.lean#L24) | [`Device.source`](../Rank2/Device/Main/Build.lean#L27) |
| 3 | [`Device.Assets.supplies`](../Rank2/Device/Assets/Supply.lean#L18) | [`Device.source`](../Rank2/Device/Main/Build.lean#L27) |
| 4 | [`Device.searches`](../Rank2/Device/Main/Search.lean#L32) | [`Device.pair`](../Rank2/Device/Main/Pair.lean#L24) |
| 4 | [`Device.Phase.restarts`](../Rank2/Device/Phase/Done.lean#L68) | [`Device.pair`](../Rank2/Device/Main/Pair.lean#L24) |
| 4 | [`Device.Assets.Inner.exists_spec`](../Rank2/Device/Assets/Inner.lean#L87) | [`Device.Assets.supplies`](../Rank2/Device/Assets/Supply.lean#L18) |
| 5 | [`Device.Pivot.advances`](../Rank2/Device/Local/Compiler.lean#L45) | [`Device.searches`](../Rank2/Device/Main/Search.lean#L32) |
| 5 | [`Device.Batch.begins`](../Rank2/Device/Batch/Compiler.lean#L60) | [`Device.searches`](../Rank2/Device/Main/Search.lean#L32) |
| 5 | [`Device.Phase.finishes`](../Rank2/Device/Phase/Done.lean#L88) | [`Device.searches`](../Rank2/Device/Main/Search.lean#L32) |
| 5 | [`Device.Phase.low_ok`](../Rank2/Device/Phase/Done.lean#L21) | [`Device.Phase.restarts`](../Rank2/Device/Phase/Done.lean#L68) |
| 5 | [`OnlineInner.Rotation.focused`](../Rank2/OnlineInner/Focus.lean#L37) | [`Device.Assets.Inner.exists_spec`](../Rank2/Device/Assets/Inner.lean#L87) |
| 6 | [`Device.Batch.certified`](../Rank2/Device/Batch/Compiler.lean#L48) | [`Device.Batch.begins`](../Rank2/Device/Batch/Compiler.lean#L60) |
| 6 | [`(private) Device.Phase.certified`](../Rank2/Device/Phase/Done.lean#L14) | [`Device.Phase.low_ok`](../Rank2/Device/Phase/Done.lean#L21) |
| 6 | [`Internal.Sack.Spin.budget`](../Rank2/Internal/SpinSpeed.lean#L74) | [`OnlineInner.Rotation.focused`](../Rank2/OnlineInner/Focus.lean#L37) |
| 7 | [`Online.Batch.Schedule.timed`](../Rank2/OnlineBatch/Schedule.lean#L28) | [`Device.Batch.certified`](../Rank2/Device/Batch/Compiler.lean#L48) |
| 7 | [`OnlineLoop.available`](../Rank2/OnlineLoop/Final.lean#L13) | [`(private) Device.Phase.certified`](../Rank2/Device/Phase/Done.lean#L14) |
| 8 | [`Large.Batch.fixed`](../Rank2/Large/Stage.lean#L31) | [`Online.Batch.Schedule.timed`](../Rank2/OnlineBatch/Schedule.lean#L28) |

## Matrix operations / 行列演算

| Depth | Declaration / 宣言 | Parent / 親 |
|---:|---|---|
| 3 | [`UniformResult.setup`](../Rank2/UniformResult/Verified.lean#L18) | [`Device.source`](../Rank2/Device/Main/Build.lean#L27) |
| 4 | [`OnlineFeed.possible`](../Rank2/OnlineFeed/Builder.lean#L23) | [`Device.Assets.supplies`](../Rank2/Device/Assets/Supply.lean#L18) |
| 4 | [`UniformMM.square`](../Rank2/UniformMM/Verified.lean#L22) | [`UniformResult.setup`](../Rank2/UniformResult/Verified.lean#L18) |
| 5 | [`OnlineThin.speed`](../Rank2/OnlineThin/Speed.lean#L66) | [`OnlineFeed.possible`](../Rank2/OnlineFeed/Builder.lean#L23) |
| 5 | [`UniformMM.fast`](../Rank2/UniformMM/Verified.lean#L10) | [`UniformMM.square`](../Rank2/UniformMM/Verified.lean#L22) |
| 6 | [`UniformElim.speed`](../Rank2/UniformElim/Verified.lean#L10) | [`OnlineThin.speed`](../Rank2/OnlineThin/Speed.lean#L66) |
| 6 | [`OAI.…Integral.witness`](../vendor/OAI/LinearAlgebra/MatrixExponent/Integral/UpperBound.lean#L307) | [`UniformMM.fast`](../Rank2/UniformMM/Verified.lean#L10) |

## Reproduce the index / 索引の再生成

After building the project, run these commands from its root. The example prints the route to the theorem for the deletion pass. Change the value of `target` to look up another declaration. Lines with no source position can appear for generated declarations.

ビルド後、プロジェクト直下で次の例を実行すると、変数の削除に関する定理までの経路を表示できます。別の宣言を調べるには `target` をその完全名に替えます。自動生成された宣言などには行番号がないことがあります。

```sh
lake env lean Refs.lean > refs.tsv
awk -F '\t' -v target='Rank2.Assembly.deletions' '
  NR > 1 {parent[$2] = $5; location[$2] = $3 ($4 ? ":" $4 : "")}
  END {
    if (!(target in location)) exit 1
    for (v = target; v != ""; v = parent[v]) route[++n] = v
    for (i = n; i > 0; i--) print route[i], location[route[i]]
  }
' refs.tsv
```

[Refs.lean](../Refs.lean) found 60,656 declarations in 3,521 files reachable through the local libraries from just this one theorem. [Integrity.lean](../Integrity.lean) instead checks every declaration in the two libraries imported by `Rank2.lean`, including supplementary results. The latter count is larger.

この索引は主定理から二つのローカルライブラリをたどって到達できる 3,521 ファイルの 60,656 宣言を含みます。一方、公理の検査では、補足定理を含め、`Rank2.lean` がインポートする両ライブラリの全宣言を調べるため、検査数はこの索引の件数より多くなります。
