# 18個の入口の費用検査

[CostAudit.lean](../CostAudit.lean) は元の6個の入口を先に検査する。続いて `Saved` の2個、`Recording` の2個、`Movement` の2個、`ServiceSteps` の6個を同じ到達集合へ加える。既存6個では呼出し18箇所と従来の費用成分が残っていることを検査し、合計では呼出し19箇所を要求する。旧入口には新しい許可を適用しない。

| 検査 | 既存6個 | 追加分 | 合計 |
|---|---:|---:|---:|
| 時間付き結果を作る式 | 2586 | 62 | 2648 |
| 加算や乗算などを分解した費用成分 | 11755 | 201 | 11956 |
| 定数などを除いた費用の先頭記号の種類 | 119 | 2 | 121 |

追加54定義の費用成分は、`additional` が定義名ごとに順序、個数、記号、引数の個数、定数の値を固定する。内訳は `MM.Result.cost` が93、`Pulse.time` が26、`List.length` が29、数値定数が51、`WindowSteps.Trace.cost` と `Movement.Log.bill` が各1。12を超える定数32個も一つずつ記載している。`moreHeads` の2件は使用定義と引数の個数まで限定した。新たな価格パラメータ、乗数、減算、条件、有限和、ゼロ額、長さヘッダーの例外は設けていない。

構文検査は定義本体と帰納型の構成子等から参照される名前をたどる。証明中の計算やテスト関数すべてを実行する仕組みではない。費用式の一致の根拠は以下の各補題である。列の長さや和は実行から読み取る統計で、列を再走査して費用を計算する処理をアルゴリズムに加える必要はない。

## 追加の入口の読み方

ここから下のパスは `FastLDMI/` からの相対パスである。各時刻の等式の対象と、証明用に観測する列を区別する。

* `Saved.Runs` と `Saved.price`（`Execution/Stored/Prices.lean`）はそれぞれ `decode` 後の `Roster.Executes`、各命令の `lower` 後の `Roster.charge` を使う。入力に請求額の欄はない。`prices` が順序を含めた各額の一致、`spent` が和の一致、`count` が個数の一致を与える。
* `Recording.Records` と `Recording.Bill`（`Execution/Recording/Visible.lean`）では上の列を `visible` で観測し、`List.Forall₂ Fee` で命令ごとに額を対応させる。`Fee` の存在量化は対応関係の定義で、`lossless` と `unique_fee` により対応する額は一意である。実行中に前像を探索したり、記録列全体を比較して分岐したりする仕様はない。
* `Movement.Runs` と `Movement.time` は実際の `Roster.Executes` に由来する `tokens` と `Token.ticks` の和を使う。`Movement/Receipt.lean` の `receipt` は同じ入力の `Evaluates` と上の実行から、各項の対応と `time + difference = r.cost` を与える。差は `Movement/Time.lean` の `refine_stream` が扱う非負の差で、プログラムの分岐条件に使わない。
* `ServiceSteps.Emits` は `Performs` の列を `code` で平坦化する。`ServiceSteps/Concrete.lean` の `bill` は選択済みの表と設定で各命令の `fee` を合計する。`ServiceFees/Flat.lean` の `method` はこの表と設定で `runNamed` を実行し、`namedBill` は返された費用だけを合計する。`primitives` と `invocations` は `route` の左右を順序を保って列挙する。`separate`、`charges` が個数と `bill = primitives の長さ + namedBill` の両方を保証する。`ServiceFees/Measured.lean` の `Measured` は各命令の正値性と真部分列での厳密な費用減少、`Faithful.costs` は発行単位ごとの分割の一意性と `bill + residual = r.cost` を表す。

## 時間付き結果を作る箇所

### Movement

`Movement/Record.lean` の `Log.result` は `z.value` と `Log.bill z = units z.path` を対にする。`Movement/Routines.lean` の `units` は局所命令を各1、`call p` を `(perform p).cost` として合計する。`issue` は同じ `p` の返り値と一要素の呼出列を作り、`issue_cost` は時刻が一致することを示す。呼出先は次の三つに限る。

* `short` と `long` は `ClosedCapsule.short` と `ClosedCapsule.long` を返す。`Movement/Select.lean` の `select` が幅と価格の比較 `g.value` を使って一方だけを選ぶ。`select_implements` はこの比較等の費用を含む `28 + z.cost + 6` を与える。
* `grid` は `Global.Sweep.doubled` の同じ結果から値と時間を取る。`Movement/Grid.lean` の `grid_exact` がこの呼出しを対応付ける。

`Log` 一般には任意の列を記述できる。実際の `Movement/Table.lean` 63、66行で `Pulse.invoke` へ渡すものは、`trial` が `quoteAll`、`low` が `raiseAll` で、いずれも選択済みの `g.kernels.menu` を渡す。`quoteAll_fits` と `raiseAll_fits` が引数の取得、局所命令、呼出し、返却を含む列で元の値との一致と費用の上界を示す。`ServiceSteps/Dispatch.lean` は同じ二入力で `moving` を呼ぶ。`ServiceSteps/Lifts.lean` の `moving_paid` は先頭の `jump` 1回を含め `Pulse.invoke r.result` の値と時刻を復元する。

### ServiceSteps

`ServiceFees/Calls.lean` の `pulseResult` は同じ `Pulse` から `val` と `time` を取り出す。`runNamed` の8枝は以下のとおり。いずれも `namedCost` が返却結果の `.2.cost` を使う。`route_rate` は各命令の元の請求額との一致を、`named_positive` は所定の表で正の費用であることを示す。

| 分岐 | 費用の取得先 |
|---|---|
| `boundary` | `Boundary.run`。選択された境界処理表を使う。 |
| `marked` | `Audit.MarkedTrace.perform`。設定の `controller` を使う。 |
| `moving` | 上の `Movement.perform`。手続きの結果をそのまま返す。 |
| `preset` | `Global.Spiral.preset`。幅の設定と入力寸法を使う。 |
| `procedure` | `ServiceSteps/Procedures.lean` の `work` が固定された7枝を実行する。`prepare` と `solve` は実際の平坦列では `unwrap` によりさらに展開される。 |
| `plan` | `planResult` が `c.rig.plan` を取り出す。`planCost` が時刻の一致を示す。 |
| `form` | `Platter.Concrete.form`。設定と当該引数で実行する。 |
| `routine` | `Audit.DemandTrace.dispatch`。後述の有限実行と対応する。 |

### 個別の費用の根拠

以下の数は各枝の局所費用である。呼び出す側で受け取る `.cost`、`.time`、事象列の長さは別に加算される。

| 関連ファイル | 局所費用と処理 | 対応を示す補題等 |
|---|---|---|
| `ClosedActions/Route.lean` | `batch` は前向きの処理、中央の `shortRun`、後向きの処理をこの順で呼ぶ。最後の組立てに23と `assemble` の7、その外側に50。`bySize` は幅の `Flight.lookup` を含み保存に15と `storeWidth` の5。 | `batch_eq`、`bySize_eq`、`width_eq`。記録の再生は `execute_cost` が各区間の費用と連結ごとの5を分ける。 |
| `ClosedActions/Runs.lean` | `runs` の打切り時は12と `singleton` の4。残りが正なら `m = min d (v.len+1)` を使い、達成量が `m` かつ `m < d` のときだけ価格と長さを引いた再帰を呼ぶ。続行時は54と `prepend` の6、他は56と `singleton` の4。 | `runs_eq`、`joins_le`、`program_time`。判定に使う量は手続きの返り値で費用は用いない。 |
| `ClosedCapsule/Source.lean` | `discharge` 14と `headLink` の6、`stop` 25、`bottom` 34、`switch` 15、`descend` 60、`walk` の不一致17、`layer` 49、`dispatch` 35と `packSide` の5、`direction` 40。 | 下記の `Audit.LayerSteps` が8種類の呼出しを実引数で記録し、各局所費用を個別の事象に展開する。 |
| `ClosedCapsule/Motion.lean` | `finish` は23と `packRates` の7、`settle` は30。`shortRun` は50、`longRun` は60。後者の `Epoch.depth n = 260*n+2` は定数回の算術であり、繰返しは `Epoch.tripper` の費用に入る。 | 各定義の `_eq`。両枝とも順序番号、初期化、移動、精算は別々に請求される。 |
| 同上 | `terminal` は43と `assemble` の7。`short` と `long` は各60。`travel` は75と `storeWidth` の5で、幅計算と選択枝も請求する。`Epoch.stages n u = min u.toNat (n+1)`。 | `terminal_eq`、`short_eq`、`long_eq`、`travel_eq`、`travel_run`。 |
| `ClosedCapsule/Packet.lean` | `launch` 96には7件の呼出しが付く。`ask` は対象なしなら4、ありなら64と `launch`。`sample` は64で任意値の分岐と結果1個の2による除算を含む。`quote` は表の作成費と64。 | 各 `_eq`、`individual_eq`。引数、順序の補足は `WindowSteps/Launch.lean` の `launch_calls` と `WindowSteps/Dispatch.lean` の `individual_iff`。 |
| `ClosedCapsule/Block.lean` | `fill` は終端3、各タイルは転記と適用を行う `castBlock` の費用に20を加える。`matrix` は30で個数と軸の表、`fill`、`merge` の時間を加える。`weld` は50で3列の `overlay` と `matrix` を加える。 | 各 `_eq`。添字への変換は `axisCode` の時間に含まれる。`Audit/Closures/Slots.lean` の `Tiles.read_painted` により、商が書込済みの範囲にあるため未使用領域の初期値は任意でよい。 |
| `ClosedCapsule/Advance.lean`、`Finite.lean` | `attach` は正の幅で60に森と行列の費用を加え、それ以外で5。`visit` は更新ありで16と `attach`、更新なしで8。`onFin` の100には準備、降順更新、距離表の各呼出しが付く。 | `attach_eq`、`visit_eq`、`down_eq`、`onFin_eq`、`checked`、`WindowSteps/Compact.lean` の `slot_eq`。 |

`ClosedCapsule.down` の基底では3操作。続行時の `WindowSteps.Trace.cost` は `WindowSteps.position` にだけ適用する。列の内容はカウンタの読出し、比較、分岐、算術の4個なので、`visit` に合わせて更新なしで12、ありで20に `attach` の時間を加える。到達名に現れる `WindowSteps.Call.run` の `elements` と `doubled` は、該当する `Pulse` の値と時間を対にする。上記の4操作には呼出命令はない。

`LayerSteps.lean` の `run_exact` は、深さ `d` の後続手続きをあらかじめ列として構築せずに済むことを示す。正の深さの入口で比較、分岐、減算を実行して局所リストを走査する。リストが空になったときだけ次の層に入る。終端・失敗を含む全分岐で元の `ClosedCapsule.build` の値と時間が一致する。`reject` は参照不足や節点種別の不一致による停止を深さによらない17操作に限る。`direction` と `orient` は外側のロードと最終処理を含む。`Phase.rank` 内のリスト長は停止証明専用である。

### 残る転記と合計

* `ClosedCapsule/Interpreter.lean` は `play`、`openAt`、`passSide`、`passMiddle`、`compute` で保存した命令を再生する。`openAt` の空枝は1で入力をそのまま返す。実行列との照合は `compute_trace`。行列の `castBlock` はテーブル化と `compute` の各費用に10を加える。
* `ClosedActions` では `bill` は同じ `Pulse` の時刻、`chain` と `next` は二処理とつなぎの1を使う。`two` は二色の処理と中間の射影、各つなぎの1、`bindPair` の実際の事象を使う。`enter` は前段と後段の費用を足し、外側の `Pulse.invoke` が1を加える。`update_cost` は `rotate` と `applyPair` のほかに `prepare`、`switch`、`install` の計13を示す。
* `ClosedPricing` の `copy_eq` は三列のコピーとゼロ行列の `Pulse.fill` の費用を保持する。`sweep_eq` はコピー、設定用の事象、`Pulse.walk` の合計に対応する。`initial_eq` は読出し・書込みの事象と `Pulse.tab` の時間を使う。`fused_cost` の26は局所事象の総数で、`rotate`、`applyPair`、合成セルを作る `Pulse.fill` を別に加える。
* `Audit/ListingErase/Motion.lean` の `interpret` は `Steps.runMicro` の事象数を使う。`Steps.micro_exact` と `interpret_eq` が外側の `Pulse.invoke` を含む対応を与える。`Movement/Threshold.lean` の `choose` は5命令の `128*m < n` 判定と実行した片枝の時間を `Pulse.invoke` に入れる。到達する使用元は `assess` で、対象数を求める `Pulse.sumOn`、両枝の各 `Pulse.tab`、必要時の `Stations.elements` が明示されている。
* 追加定義の費用に現れる29個の `List.length` はいずれも局所事象列に対するもの。寸法の証明に現れる `slots_ok` は `Audit/ListingErase/Counter.lean` の `count_ready` の整合性を使う。`Audit/Harvest/Vector.lean` の `vector` は書込みカウンタ `next` と `l.length` の一致を用いる。これらを配列の実行時一括比較として請求する箇所はない。

`Gate/Console/Series.lean` の `Gate.Control.series` はバッチを呼ぶ直前に条件を課すための汎用補題である。`Law.batch_run` により入力は同じページから取得した `digits` と `(mem, extra の中身)` である。その他の手続きの全分岐を `isolated` で検査し、`Console.Series` の合成により命令ごとの条件を出力全体に伝える。[Gate.batches](../FastLDMI/Gate/Restricted.lean) と [Gate.issued](../FastLDMI/Gate/Roster.lean) が、一般入力から到達する全てのバッチについてこの仮定を証明する。

### 追加の有限実行

`Audit/DemandTrace/Model.lean` の `dispatch` は `request` に対する決定的な `Pulse.call` である。任意の引数への実行可能性は主張しない。`Audit/DemandTrace/Domain.lean` の `solve_domain` は所定の物理的な探索場面、幅および整合性の仮定の下で、呼出列の各 `routine s H x` に対し `∃ y t, request c s H x y t` を与える。`ServiceSteps/Bounded.lean` の `Audit.DemandTrace.dispatch_paid` はこの前提から、前置費用0の `Calls.Linked` を示す。

`Audit/DemandTrace/Solve.lean` の `dispatchQuery` は引数を準備して同じ `dispatch` を一度呼ぶ。`Protected.agrees` と `Protected.transfers` が元の `Platter.Concrete.query` の値と `38 + dispatch.time`、有限実行証拠の引継ぎを示す。したがって、前置38を `routine` に再び上乗せすることはない。[Gate.authentic](../FastLDMI/Gate/Receipt.lean) は、実際の命令の全出現についてこの有限実行証拠を与える。
