# 分岐の判定に使った手続きの費用

[FastLDMI.BranchGuards](../FastLDMI/BranchGuards.lean) が補助証明をまとめています。判定を実行し、その返り値で分岐してから結果を返す処理では、返り値の式に判定対象が現れないことがあります。例えば、探索に失敗し定数を返す場合です。こうした箇所では、成功時と失敗時の両方で判定の費用を計上する必要があります。

## 検証に使う実行規則

[ControlFlow.Block](../FastLDMI/Audit/Guards/Core.lean) は、処理を呼び出し順に記録するための記法です。各節は次のいずれかです。

* `use p k` は手続き $p$ の返り値を $k$ に渡します。呼び出しの費用は $p$ 自身から得て、続きの費用に加えます。
* `finish x ops` は結果 $x$ を返し、この経路の局所操作の列 `ops` に1件1単位を計上します。

`Block.exact_duration` はこの記録の費用と、返り値と一緒に算出した費用が一致することを示します。`Block.subcall` は、記録中の個々の手続きの費用が全体の費用以下になることを示します。呼び出しは順番を保ちます。局所操作は分岐ごとに末尾にまとめており、この記録は局所操作と呼び出しが交互に現れる細かな順序までは表しません。

## 対応先

次の13定理は、分岐を含む一段の実行で返り値と費用がともに一致することを示します。再帰を行う場合は、実際の引数に対する再帰呼び出しを記録します。再帰に入らない場合は、その費用を加えません。元の定理と同じ入力条件と燃料の範囲で使えます。

| 定理 | 判定の対象 |
| --- | --- |
| [Gliding.Ruler.seek_charged](../FastLDMI/Audit/Guards/Seek.lean) | 問い合わせた位置での応答 |
| [Gliding.Ride.drive_charged](../FastLDMI/Audit/Guards/Drive.lean) | 候補検査での発見 |
| [Gliding.Epoch.tripper_charged](../FastLDMI/Audit/Guards/Tripper.lean) | 反復中の発見と更新 |
| [Gliding.Tourney.discover_charged](../FastLDMI/Audit/Guards/Discover.lean) | 最小の候補の時刻と適格性 |
| [Gliding.Flight.runs_charged](../FastLDMI/Audit/Guards/Flight.lean) | 選択した大きさに達したか |
| [DTree.Match.chunks_charged](../FastLDMI/Audit/Guards/Chunks.lean) | 区間を切った後で残りが空か |
| [DTree.Split.choose_charged](../FastLDMI/Audit/Guards/Select.lean) | 分割時に走査結果が得られたか |
| [Gliding.Boxes.form_charged](../FastLDMI/Audit/Guards/Box.lean) | 収集した添字列の長さ |
| [Gliding.Ship.ask_charged](../FastLDMI/Audit/Guards/Packet.lean) | 領域を計算して有効な箱が得られたか |
| [Arms.Finish.probe_charged](../FastLDMI/Audit/Guards/Probe.lean) | 行列要素が零か |
| [Arms.Finish.search_charged](../FastLDMI/Audit/Guards/Search.lean) | 組にできる相手が見つかったか |
| [Arms.DNS.doubled_charged](../FastLDMI/Audit/Guards/Doubled.lean) | 閾値を増やす必要があるか |
| [Odd.solve_charged](../FastLDMI/Audit/Guards/Divide.lean) | 分割後に左右の寸法がともに減るか |

加えて、[CallTree.decideNext_eq](../FastLDMI/Audit/CallTree/Decision.lean) は重み付き処理の再試行判定に対応します。前後の個数、同じ領域にとどまるかの検査、必要な場合だけ実行する再試行判定を個々の基本操作に展開します。末尾に集める列はなく、ここでは基本操作の順番も記録します。
