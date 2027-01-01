# 18 個の起点での実引数検査

[OperandAudit.lean](../OperandAudit.lean) は、元の 6 定義からの検査を保ったまま、さらに 12 定義を調べます。検査する定義と補助証明は Lean の環境から直接読みます。主定理の仮定にこの検査の成功を追加する必要はありません。

## 何を確認するか

* `Executes`、`Evaluates`、`Global.Program.Transcript.cost`、`Operates`、`operationCount`、`Instructions` の順に旧 6 起点を登録し、この集合から到達する全項で従来の許可規則、個別表、7 個の構文検査例と 19 件の定理の文を照合します。
* 続いて [Saved.Runs と price](../FastLDMI/Execution/Stored/Prices.lean)、[Recording.Records と Bill](../FastLDMI/Execution/Recording/Visible.lean)、[Movement.Runs](../FastLDMI/Movement/Receipt.lean) と [time](../FastLDMI/Movement/Time.lean)、[ServiceSteps.Emits、method、namedBill](../FastLDMI/ServiceFees/Flat.lean)、[bill](../FastLDMI/ServiceSteps/Concrete.lean)、[primitives と invocations](../FastLDMI/ServiceFees/Separate.lean) から、未訪問の定義を同じ規則で検査します。起点は相異なる 18 個の定義として実在する必要があります。
* 追加分の個別表 `more` は定義名、操作と実引数の位置、入れ子の式の形、重複回数で照合します。旧 6 起点の照合が先に独立して終了するため、追加分に同じ式を置いて旧式の脱落を埋めることはできません。新しい個別行にも `extendedWitnesses` の登録が必要です。そこに記した補助定理の文が対象定義に実際に言及しているか検査します。
* 台帳は構文の出現数を数えます。依存型の項では、一つのプログラムが複数の引数に現れることがあります。例えば、`Replay p` の値や添字を計算するコードと、その型で参照される `p` は別々に検査されます。各行を動的な課金回数とは解釈しません。特に `Recording.visible` や `primitives`、`invocations` は実行記録の数学的な観測です。これらのリストを生成して次の分岐の条件とする必要はありません。
* この検査では指定したデータ引数を調べます。定理の証明本体を解析せず、高階引数一般の意味も判定しません。補助定理の対象、結論、前提を読む必要があります。従来版の範囲は [Operands.md](Operands.md) にあります。

## 個別表の追加と実行上の意味

各数値は現在の検査対象に対するものです。各項目に対する検査対象の定理名は `extendedWitnesses` にあります。追加した機械証明は名前空間 `FastLDMI.Audit.Operands.Service` の [Service](../FastLDMI/Audit/Operands/Service.lean)、[History](../FastLDMI/Audit/Operands/History.lean)、[Successor](../FastLDMI/Audit/Operands/Successor.lean) です。

### 需要に応じた探索とマーク更新

| 検査した項 | 出現数 | 対応する操作 |
| --- | ---: | --- |
| [DemandTrace.dispatch](../FastLDMI/Audit/DemandTrace/Model.lean) | 1 | `Pulse.call` の空集合 2 個と 0 の組は未定義時の既定値です。[dispatch_paid](../FastLDMI/ServiceSteps/Bounded.lean) は指定の引数で有限の実行があるとき、その返り値と課金が子の実行から定まることを示します。この条件を満たす枝で既定配列の構築は不要です。実際に発行された全件に対しては [Gate.authentic](../FastLDMI/Gate/Receipt.lean) が有限実行を保証します。 |
| [DemandTrace.query](../FastLDMI/Audit/DemandTrace/Solve.lean) | 0 | `dispatchQuery` が引数を準備し、`dispatch` を一度呼びます。既定値は上の 1 件に集約されます。[query_calls と query_time](../FastLDMI/Audit/DemandTrace/Inquiry.lean) で、6 回の射影と格納に 18、4 回の二項組と格納に 20 を計上します。 |
| [DemandTrace.take](../FastLDMI/Audit/DemandTrace/Take.lean) | 3 | `Eq.rec` は幅が一致した後、既存の参照の添字型を合わせる操作です。幅の両方向の比較と論理積を含み、空の場合は 4、不一致は 18、一致は 20 操作です。 |
| [MarkedTrace.configured と positive](../FastLDMI/Audit/MarkedTrace/Pivot.lean) | 2 と 6 | `move` と `change` は既存の行列・マスクを保持する 2 つの入口です。入口の読出しと格納に計 4。呼び出したときの動作は [configured_order と positive_order](../FastLDMI/Audit/MarkedTrace/OrderReply.lean) および [実行の計数](../FastLDMI/Audit/MarkedTrace/RunCount.lean) にあります。後者の経路ではピボット後の行列を用います。 |

### 軸・カウンタ・履歴

| 検査した項 | 出現数 | 対応する操作 |
| --- | ---: | --- |
| [HarvestTrace.history](../FastLDMI/Audit/Harvest/History.lean) | 1 | `slots (k+1)` の最終添字は既知の `k` です。[fill_spec と history_exact](../FastLDMI/Audit/Operands/History.lean) は添字 0 から上端 `k` までを順に書く実装を示します。以前の値が任意でも、全欄を上書きしてから後続の時系列処理に渡します。初期化の時計は `4 + 5*(k+1)`。空の履歴でも行 0 を書きます。 |
| [HarvestTrace.publish と iterate](../FastLDMI/Audit/Harvest/History.lean) | 3 と 1 | `Fin.succ` が指す添字は、直前の有料の `plus` の結果と一致します。[publish_exact と iterate_exact](../FastLDMI/Audit/Operands/History.lean) で、前の行を使った本体の時間に 13、時系列ループでは各本体に制御の 9 を加えることを示します。 |
| [HarvestTrace.numbering](../FastLDMI/Audit/Harvest/Names.lean) | 3 | 4 つの `_proof` は記録の性質を証明する欄です。実データは [indices](../FastLDMI/Canopy/Names.lean) が作る 2 個の添字と 2 表です。[numbering_exact](../FastLDMI/Audit/Operands/Successor.lean) は `k+2 ≤ m` のもとで結果と所要時間 `40 + 5*k + 11*m` を同時に示します。 |
| [HarvestTrace.advance](../FastLDMI/Audit/Harvest/Search.lean) と [extract](../FastLDMI/Audit/Harvest/Tape.lean) | 3 と 2 | 正の残量 `n+1` は入力にある値です。1 を引いて再帰します。[advance_exact と extract_exact](../FastLDMI/Audit/Operands/Successor.lean) は前者で早期停止なら 13、続行なら 17 に子と候補判定の時間を加算します。後者は探索に 14、成功して継続する枝では探索・取出し・再帰の時間に 25 を加えます。 |
| [ListingErase.assemble](../FastLDMI/Audit/ListingErase/Counter.lean) | 2 | `addressAxis` は元の軸と既知の長さの有限軸の直和です。`from_columns` と `count_ready` が長さの由来を示し、`assemble_eq` が有料で列挙したアドレスを 2 表の構築に使う手続きを照合します。 |

### 価格処理

| 検査した項 | 出現数 | 対応する操作 |
| --- | ---: | --- |
| [ClosedActions.enter](../FastLDMI/ClosedActions/Call.lean) | 1 | [enter_exact](../FastLDMI/Audit/Operands/Service.lean) は両方の子に返り値と時間を再現する実行があるとき、最初の実際の返り値を次に渡す 1 ジャンプと両実行からこの処理を再現します。 |
| [ClosedActions.program](../FastLDMI/ClosedActions/Runs.lean) | 2 | 既存の軸順序を `phase` が走査し、`rows` が表を作り、`runs` がその両方の返り値で走ります。`program_eq` で値と時間の両方を照合します。 |
| [ClosedActions.two](../FastLDMI/ClosedActions/Two.lean) | 1 | `fst` の入力は最初の `program` の返答です。元の時計にはその全時間、射影、第 2 実行、返答の組立て、3 個の継続への移行が入ります。 |
| [ClosedActions.reorient](../FastLDMI/ClosedActions/Sprint.lean) | 1 | 所有者とマスクの作成後に `direction` を実行します。引数の証明は幅 2 が正であることを示します。 |
| [ClosedPricing.initial](../FastLDMI/ClosedPricing/Solve.lean) | 1 | [writeGroup と group_exact](../FastLDMI/Audit/Operands/Service.lean) は一つの参照を複数セルに書く処理を [Evaluation.array](../FastLDMI/Execution/Steps/Array.lean) により再現します。子の表作成のほかに入場 1、読取り 2、割当て 1、格納 2 です。 |
| [ClosedPricing.solve](../FastLDMI/ClosedPricing/Solve.lean) | 1 | 正の残量 `k+1` から `minus` で 1 を引き、前処理が返した子で再帰します。`solve_eq` は同じ処理と時計を持つ元の手続きへの帰着です。 |
| [ClosedPricing.run と sweep](../FastLDMI/ClosedPricing/Pricer.lean) | 1 と 2 | [Bin.owner](../FastLDMI/Tier/Disk.lean) は空表か既存の印の表への参照です。`sweep` の 2 引数は先行 `copy` と `setup` の返答の 2 欄で、走査の時間にこれら両方の時計が入ります。 |

### 制御とサービスの引渡し

| 検査した項 | 出現数 | 対応する操作 |
| --- | ---: | --- |
| [ListingErase.interpret](../FastLDMI/Audit/ListingErase/Motion.lean) | 1 | 同じ `runMicro` から値とイベントの長さを得ます。`interpret_eq` は評価器と時計を含めて同じであることを示します。 |
| [Movement.choose](../FastLDMI/Movement/Threshold.lean) | 1 | [checkSize と choose_exact](../FastLDMI/Audit/Operands/Service.lean) は定数 128、引数の読取り、積、直前のカウントとの比較、分岐と入場の計 6 を明示します。真偽に応じて該当する子だけを実行します。この補題の前提は各子の値と時間を再現する実行です。 |
| [ListingErase.routes](../FastLDMI/Audit/ListingErase/Book.lean) と [Roster.table](../FastLDMI/Execution/Roster/Table.lean) | 4 と 4 | 個別幅、全幅、一括前進、低価格更新の呼出しです。`routes_eq` と [mounted](../FastLDMI/Execution/Roster/Mounted.lean) が元の呼出しとの対応を示します。各 `invoke` の時間は入場の 1 に渡した処理の時間を加えたものです。 |
| [Movement.table](../FastLDMI/Movement/Table.lean) と [ServiceSteps.work](../FastLDMI/ServiceSteps/Procedures.lean) | 4 と 2 | [coverage](../FastLDMI/Movement/Coverage.lean) が全引数に対し返り値の一致と時間が増えないことを示します。個別と一括前進には [quote_eq](../FastLDMI/ClosedCapsule/Packet.lean)、[onFin_eq](../FastLDMI/ClosedCapsule/Finite.lean) があります。後者 2 件は [execute_paid](../FastLDMI/ServiceSteps/Effect.lean) で指名された手続きの返答と時間に接続されています。 |

## 検証記録

Lean 4.28.0 の検査結果です。[検証スクリプト](../verify.sh) がこの検査を行います。

| 範囲 | 宣言 | データ引数 | 個別行 | 補助定理 |
| --- | ---: | ---: | ---: | ---: |
| 旧 6 起点 | 15,817 | 11,541 | 291 | 19 |
| 全 18 起点 | 17,564 | 15,365 | 344 | 45 |

全体で `Pulse.ref` の直接適用 4,158、部分適用 94、接続 13、構文検査例 7。個別の出現記録を追加したのは 25 宣言にわたる 53 行です。
