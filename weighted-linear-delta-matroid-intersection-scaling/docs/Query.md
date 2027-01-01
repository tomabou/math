# 根の探索で使う部分問題の呼出しと解の復元

[QueryAudit](../FastLDMI/QueryAudit.lean) の補題は `FastLDMI.Audit.QueryTrace` にあります。
[Demand.md](Demand.md) の `solve` に現れる二つの呼出しのうち、後者の
[Platter.routine](../FastLDMI/Platter/Query.lean) を対象にします。
通常のパリティ探索に渡す行列を作り、その解から元の軸の解と利得を復元する手続きです。

[Global.Finder.Batch.task](../FastLDMI/Global/Finder/Batch.lean) は呼出しと呼出しの間で行う固定個数の操作を、
整数の和で記述しています。[fixed_operations](../FastLDMI/Audit/QueryTrace/Split.lean) では、
入力ごとに操作列を作り、その長さから同じ定数 38 を得ます。

| 場所 | 呼出しを除く処理 | 操作数 |
| --- | --- | ---: |
| [feed](../FastLDMI/Audit/QueryTrace/Feed.lean) の行列作成まで | 引数から 3 回の成分取得、行列作成へのジャンプ | 7 |
| 同じく通常の探索まで | 3 回の成分取得、引数の組の作成、探索へのジャンプ | 11 |
| [gather](../FastLDMI/Audit/QueryTrace/Gather.lean) の端点選択まで | 探索結果の成分 2 個と保存した表の参照を取得し、選択へジャンプ | 7 |
| 同じく復元まで | 3 回の成分取得、引数の組の作成、復元へのジャンプ | 11 |
| [settle](../FastLDMI/Audit/QueryTrace/Settle.lean) の終了時 | 出力処理へのジャンプ、外側への復帰 | 2 |

一成分の取得には元の組の読込みと欄の参照を用います。組の構築は二つの読込みと二つの格納です。
成分は個別の変数に直接受け取ります。証明でまとめた二つの観測値は実行時に組を新たに作る命令ではありません。

## 入力に依存する費用

* [Slot](../FastLDMI/Audit/QueryTrace/Slot.lean) と [Build](../FastLDMI/Audit/QueryTrace/Build.lean) は、各座標の利用可否を調べ、
  必要なときだけ行列要素を読み、元の [Emit.write](../FastLDMI/Arms/Emit.lean) と [Emit.select](../FastLDMI/Arms/Selection.lean) の命令を実行します。
  これらの命令の計測には [runMicro](../FastLDMI/Execution/Steps/Micro.lean) を使います。
* [Extract](../FastLDMI/Audit/QueryTrace/Extract.lean) は、初期配列の構築、全軸の走査、出力マスクの書込みを含みます。
  [Mark](../FastLDMI/Audit/QueryTrace/Mark.lean) は選択された点について三つの配列を順に読み、記録済みの書込み手続きをその時点のマスクに適用します。
  [Marks](../FastLDMI/Audit/QueryTrace/Marks.lean) は各呼出しの結果を次へ渡します。
  `extract_sites` により、呼出しは選択された点だけに対して、軸リストを末尾から読む順に一回ずつ起こることが分かります。
  各回の費用は実際に適用した手続きの費用です。
* [Finish](../FastLDMI/Audit/QueryTrace/Finish.lean) は、端点のマスクを走査して件数を求めてから半分にし、元の対を表すマスクも一要素ずつ書きます。
  集合の濃度やマスクの射影を単位費用で取得しません。

## 元の実行との関係

[performs_iff と routine_iff](../FastLDMI/Audit/QueryTrace/Routine.lean) は、
通常探索の前後の処理を展開した実行と、元の手続きの関係が、解と総費用の両方について同値であることを示します。
どちらの記述でも通常探索が呼ばれるのは一回です。
この内部手続きの時間は、実際に渡した行列と要求に対する実行が供給します。

[run_iff](../FastLDMI/Audit/QueryTrace/Demand.lean) がこの同値性を外側の `DemandTrace.solve` へ接続します。
[total](../FastLDMI/Audit/QueryTrace/Total.lean) は、元の探索に必要な入力条件から、非スキップの小成分の処理を含む実行の存在と、
返答と総費用に一致する展開後の実行を導きます。
`QueryTrace` のうち、この二つのファイルだけが外側の `DemandTrace` を参照します。
