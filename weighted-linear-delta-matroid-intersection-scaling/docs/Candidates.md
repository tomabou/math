# ピボットの選択と正規化

[FastLDMI.CandidateAudit](../FastLDMI/CandidateAudit.lean) から読み込めます。名前空間は `FastLDMI.Candidates` です。元の `Adapt.pick` の添字列を長さのカウンタで実装し、その呼び出し元の値・費用がともに変わらないことを示します。

## 選択

[Step](../FastLDMI/Execution/Candidates/Step.lean) は二つの候補のどちらを採るか決める処理に、配列の参照と読み出しを4組、零判定2回、零判定のビットの否定1回、価格比較1回、論理和と論理積1回ずつ、分岐・移動・再開の3操作を使います。計17操作です。価格が同じ候補では先頭側を優先します。

[Counter](../FastLDMI/Execution/Candidates/Counter.lean) は残りの要素数を検査し、一つ減らしてその値を次の添字として使います。長さ $n>0$ のとき、初期値の設定と最後の検査を加えると $2+19n$ 操作です。`scan_eq` は結果と費用が元の [pick](../FastLDMI/Adapt/Pick.lean) と一致することを示します。

* [preferred_eq](../FastLDMI/Execution/Candidates/Priority.lean) は、先に試したい候補が一つ指定された場合を扱います。入力の行番号から指定候補を読み出し、一セルのリストを作り、通常の走査後にその候補との比較を行います。`preferred_exact` は、非零の入力行での選択基準と費用 $32+19n$ を与えます。
* [mounted_eq](../FastLDMI/Execution/Candidates/Mounted.lean) は古いピボットの再利用を判定する手続きに、このカウンタで選んだ候補を渡します。

## 正規化

[Expression](../FastLDMI/Execution/Candidates/Expression.lean) は、スカラー式の構文を解釈して値と費用の対を返します。入力行、価格、マスクは一要素ずつ読みます。[Cells](../FastLDMI/Execution/Candidates/Cells.lean) に四種類の式と費用の照合があります。

| 式 | 計算 | 一要素の演算費用 |
| --- | --- | ---: |
| `clip` | 価格と選択添字による係数の保持判定 | 14 |
| `ratio` | ピボットの逆数と係数の積 | 6 |
| `delta` | 選択添字の単位ベクトルを差し引く | 6 |
| `update` | マスクと符号に応じて価格を更新 | 12 |

一つの表の作成には、各要素の演算に加えて、継続判定・書き込み・添字更新のため一要素3操作と、初期化・終了に3操作が必要です。これを四表について加えます。[マスクからの要素収集](../FastLDMI/Execution/Candidates/Gather.lean) には $5+14n$ 操作を使います。[normalize_eq](../FastLDMI/Execution/Candidates/Normalize.lean) は元の正規化と完全に同じ結果・費用を返すことを示します。全体の費用には入力の取得、引き渡し、8欄のレコード作成、出力の2欄も含みます。

$$
(2+19n) + (12+50n) + (5+14n) + 18 = 37+83n.
$$

`normalize_valid` は非零の入力行に対して、返された行の選択位置が非零であることと、価格ベクトルの更新式、上記の費用を同時に証明します。

## リストの長さと判定

[First](../FastLDMI/Execution/Candidates/First.lean) の `first` は入力を一度コピーし、次の空き番地を取得します。先頭要素があるかどうかの判定にはこの値を使います。`scope`、`emit`、`items` の[三か所への適用](../FastLDMI/Execution/Candidates/Installed.lean) では、それぞれ後続処理も含めて値と時間が一致します。

[Threshold](../FastLDMI/Execution/Candidates/Threshold.lean) は、集合を走査した直後の累積値と既存の制御変数を入力とします。呼び出し、定数128との乗算、比較で計3操作になり、元の `Gliding.Stations.assess` の返り値と費用を変えません。
