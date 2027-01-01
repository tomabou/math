# 探索の採点手続き

[FastLDMI.TrailSteps](../FastLDMI/TrailSteps.lean) は `Arms.TJ.Cull.Trail.score` を、実際の値と [Steps.Event](../FastLDMI/Execution/Steps/Events.lean) の列を返す処理に展開します。元の `terminalSteps` と `splitSteps` はリストの長さだけを保存します。ここで証明する一致は、返り値と経過時間についてです。演算の種類には新しい実行列を使います。

[run](../FastLDMI/TrailSteps/Correct.lean) は入力の木、平面、マスク、既存のビット列から実行します。`score_eq` は指定した体のゼロ判定を使ったとき、`standard_score` は既存の等値判定でゼロを調べたときの一致です。正しい入力を表す追加の条件はなく、再帰中に費用や記録済みのイベントを次の値の選択に使いません。`run_bound` は返すビット列の順序と、節点数の120倍という上界を保ちます。

| 処理 | 局所操作数 | 内容 |
| --- | ---: | --- |
| [末端](../FastLDMI/TrailSteps/Terminal.lean) | 40 | 差のゼロ判定、二つの判定結果、先頭への1ビット追加、返却 |
| [単一の子](../FastLDMI/TrailSteps/Frame.lean) | 12 | マスクの読み出し、先頭への1ビット追加、末尾呼出し |
| 分岐の左呼出し前 | 50 | 継続の保存9、平面の変換13、左入力の作成19、引数の受渡し9 |
| 左から右への移行 | 45 | 左の返り値4、向きの選択4、右入力の作成28、引数の受渡し9 |
| 右からの復帰 | 25 | 右の返り値4、係数の合成と返却21 |

[branch_order](../FastLDMI/TrailSteps/Correct.lean) で局所操作の間に左右の再帰のイベント列がこの順で入ります。左の返したビット列を右に渡し、右の返したビット列をそのまま親に渡します。分岐でのリスト連結は不要です。[guarded_trace と legal](../FastLDMI/TrailSteps/Guard.lean) は、除数がゼロなら定数を取り出し、非ゼロなら除算する6操作を示します。

[基本操作](../FastLDMI/TrailSteps/Primitive.lean) の連結は実行の記録を作るための定義です。配列・リスト・部分木は参照で受け渡します。記録を作るリスト自体はアルゴリズムのデータではありません。
