# 逆表を参照する二つの出力手続き

[FastLDMI.Emission](../FastLDMI/Emission.lean) の名前空間は `FastLDMI.Emission` です。入力の添字の組と出力の位置を対応させる表を作り、その表から出力の各ビットを求めます。定理はマスクの内容や端点の選び方に仮定を置きません。

* [installed_pick](../FastLDMI/Emission/Installed.lean) は、実際の報告を渡した `DTree.Root.pick` と、配列を直接渡す `directPick` の `Pulse` の等式です。`installed_project` は内部の `DTree.Root.project` に対する値と費用の等式です。
* [installed_maximum](../FastLDMI/Emission/Installed.lean) は同じ二つの配列を最大化側の `Tier.Maximum.picker` に渡す場合の等式です。最初の位置の読取りにも逆表を使います。
* [regular_eq と balanced_eq](../FastLDMI/Emission/Installed.lean) は、通常の `Admission.panel` が選ぶ `DTree.sparse` と、一段の処理で `Admission.clean` が選ぶ `DTree.Rapid.dense` にそれぞれ代入した等式です。

## 表の準備

[Arrays](../FastLDMI/Emission/Arrays.lean) の `columns_exact` は、`OrderTape.arrays` の順方向の欄が `rank` の計算結果であり、逆方向の欄が、並べた一覧を配列化した列であることを示します。`columns_vector` に現れる添字のキャストは、同じ長さの範囲の証明だけを変えます。

[lookup_address](../FastLDMI/Emission/Installed.lean) は、出力位置 `i` に対して、連続書込みの表のアドレス `i.val` に格納した添字を読み、その添字を次のマスク読取りに用いることを示します。二つの読取りを合わせて8操作です。

`prepare` は [連続書込み](../FastLDMI/Execution/Headers/Copy.lean) でジョブ列を作り、元の `Tier.Stream.order` と同じ複製と順序決定をしてから、逆表も連続書込みで作ります。ジョブ数には書込みが終わった位置を使います。`prepare_cost` は、これらの時間が `Tier.Stream.buildReport` の先頭にそのまま含まれ、その後に `widthGrid` と `process` と最終の返却が続くことを示します。呼出し側は二つの参照をそのまま利用し、この準備をやり直す必要はありません。

## 1ビットを作る操作

[Selection](../FastLDMI/Emission/Selection.lean) の `select_exact` は端点候補ごとの12操作です。存在ビットと二つの比較用レジスタを用います。端点がないときは候補自体を両方に入れ、存在ビットにより結果を偽にします。比較に使うための型の既定値は不要です。

`rootBit_exact` と `maxBit_exact` は、それぞれの逆引き結果を使う27操作です。まず出力位置から添字を逆引きし、その添字のマスクのビットを読みます。二つの読取りが計8操作、種類の判別と引数の取得が3操作です。次の12操作で、端点なら端点対の比較か選択済み端点マスクの読取りを行います。補助添字なら端点なしの判定を使います。最後の4操作は、先に読んだビットが真なら真を、偽なら今の判定結果を返す処理です。

## 全体の走査と時間

[Scan](../FastLDMI/Emission/Scan.lean) の `Kernel` の種類は三つです。端点対の判定、通常の逆引き、最大化の逆引きです。手続きや価格を追加する欄はありません。`scan_order` は一覧順に計算して、戻りに逆順で書くことを示します。`written` は各出力位置がちょうど一度書かれることを示します。配列の初期値を読みません。`numbers_eq` は出力の添字列を作るときの各後続数計算も含みます。

[Masks](../FastLDMI/Emission/Masks.lean) の `root_eq` と `maximum_eq` は、出力をビット配列のまま返し、仕様上だけその台を有限集合と見たときに、それぞれの `emit` の値と時間が得られることを示します。イベント列や書込み位置の履歴は照合用です。実行時にそれらの列を別に保存する必要はありません。

逆表の長さを `m`、端点候補の軸の全長を `a.len` としたときの総時間は次のとおりです。選ばれた端点数やマスク中の真のビット数には依存しません。

| 定理 | 計上範囲 | 単位操作数 |
|---|---|---|
| `numbers_time` | 位置の一覧の作成 | `6*m^2 + 7*m + 6` |
| `root_time` | 位置の一覧と二つの出力マスク | `6*m^2 + 41*m + 19*a.len + 42` |
| `maximum_time` | 位置の一覧と最大化側の出力マスク | `6*m^2 + 41*m + 25` |

## 呼出し元

[project_eq](../FastLDMI/Emission/Project.lean) と [exchange_eq](../FastLDMI/Emission/Project.lean) はともに、実際の探索結果を受け取って出力マスクを作ります。既存の探索と行列処理は値も費用もそのまま引き継ぎます。引数は各1回の読取りと書込みで渡し、各呼出しと復帰にも1操作ずつ計上します。

* `project` では5個、7個、4個の引数を順に渡します。返却を含む局所時間は39操作です。
* `exchange` では2個、5個、2個、2個、9個、3個の引数を渡します。子処理が必要とする6項目の記録の確保と書込み、返却を含めて66操作です。`request_eq` によりこの記録から呼ばれるのは元の `DTree.answer (DTree.sparse K G)` です。
