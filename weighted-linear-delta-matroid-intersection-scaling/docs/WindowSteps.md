# 窓の処理での引数と返答の受け渡し

[FastLDMI.WindowSteps](../FastLDMI/WindowSteps.lean) の名前空間は `FastLDMI.WindowSteps` です。対象は [窓の処理](../FastLDMI/Window) で、同じ並びの命令ラベルを繰り返して局所時間を与えていた下表の6箇所です。各手続きは、計時前の返り値と動作列を返します。列の順序は実際の引数と返答に沿って定めます。以前のラベル列との照合は、その役割である時間の一致について行います。

[Service](../FastLDMI/WindowSteps/Service.lean) には局所動作と、ここで直接呼ぶ各手続きの引数型があります。`read` と `put` は既にある一語または参照の読取りと書込み、`move` はその両方、`pass` はさらに受領側の読取りも含みます。`call` は呼出しと復帰、返答の保存に各1操作を使います。配列の各欄を操作する時間は各手続き自身の時間に含めます。`bind_log` と `bind_cost` は二つの動作列の連結と加算を、実際に返された値を使って結びます。動作列を回収する `calls` は観測用で、制御に使いません。

| 対象 | 局所時間と証明 |
| --- | --- |
| [Cells.layer](../FastLDMI/WindowSteps/Node.lean) | `node_eq` は呼出し元の深さの検査とタグ分岐5操作を含めます。`layer_eq` で内部節点の本体59操作と合わせて64。三つの列、疎な行、子の表の順です。`children` には小さい深さと子の配列を渡し、子の処理は `Cells.copyAll` に固定します。打切りと葉は6操作、二つの行列を持つ節点は行コピーのほかに16操作です。 |
| [Tiles.weld](../FastLDMI/WindowSteps/Weld.lean) | `weld_eq` は二つの参照の読取り2、三つの列の呼出し各8、行列の修復の呼出し17、出力の組立て7で50です。 |
| [Tiles.attachTo](../FastLDMI/WindowSteps/Attach.lean) | `empty_log` は空の箱で5操作、呼出しなしを示します。`attach_eq` は正の箱で大きさの検査4、欄の読取り6、再添字付け用の参照の保存8、森の設置の呼出し12、有限軸の作成7、結合の呼出し23で60です。 |
| [Ship.launch](../FastLDMI/WindowSteps/Launch.lean) | `launch_eq` の7回の呼出しの局所時間は順に15、16、11、5、5、17、27で96です。`launch_calls` がそれぞれの実引数を示します。 |
| [Ship.quote](../FastLDMI/WindowSteps/Dispatch.lean) | `quote_eq` は場面から引数を取り出す34、九つの引数を渡す27、呼出しの3で64。`individual_iff` は外側の `Pulse.invoke` の1も含めた同値です。 |
| [Convoy.perform](../FastLDMI/WindowSteps/Batch.lean) | `perform_eq` はパケットの一括準備までの64、逐次更新の呼出し14、距離表の更新の呼出し19、返答の組立て3で100。`perform_calls` は、準備済みパケット表から更新を始める順序を証明します。`advance_iff` は外側の1操作も含めます。 |

`layer_calls`、`weld_calls`、`attach_calls` は [Attach](../FastLDMI/WindowSteps/Attach.lean) に、`quote_calls`、`perform_calls` は [Batch](../FastLDMI/WindowSteps/Batch.lean) にあります。

実際のサービスで使うサイトの軸は `Axis.fin` です。[Compact](../FastLDMI/WindowSteps/Compact.lean) の `advance_fin` は、更新するサイトの一覧をあらかじめ作らず、幅から1ずつ減らす同じ時間の手続きで `Convoy.advance` を表します。終端と空の軸は3操作。継続するときはカウンタ制御4操作を含め、更新なしで12、更新ありで20に当該 `attachTo` の時間を加えます。`seq_last` はリスト末尾に相当するサイトを先に処理することを示します。

ここでの `Call.run` は指定された下位手続きをそのまま呼びます。とくに行列の修復では、渡されたパケットに既に入っている `Session.Capsule` を使用します。上記の等式はパケット自体の妥当性に依存しません。疎な行の読取りと密な作業表への書戻しは [GuardRows](GuardRows.md) に、局所的な幅と移動量の計算は [Counters](Counters.md) に別々の検査があります。
