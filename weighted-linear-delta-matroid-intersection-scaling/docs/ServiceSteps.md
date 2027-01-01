# 検索を含む呼び出し列の実行と命令別費用

[主定理](../FastLDMI/Main.lean) は各入力とその実行記録に対し、[ServiceSteps.Bounded](../FastLDMI/ServiceSteps/Bounded.lean) を与えます。[instructions_D25W](../FastLDMI/Statement.lean) は、展開した疑似コードの命令に料金関数を適用して足した値について直接上界を述べる系です。

## 実行の単位

* [Setup](../FastLDMI/ServiceSteps/Setup.lean) はプログラムで決まる表、入力の寸法、価格の設定、キャッシュ、探索器を束ねます。[install](../FastLDMI/ServiceSteps/Chosen.lean) で主定理のプログラムと寸法を指定します。体の判定には引数として与えた零判定を使います。
* [Item](../FastLDMI/ServiceSteps/Items.lean) は基本操作、制御、実引数を持つ名前付きの手続きのいずれかです。操作そのものに任意の請求額を書き込む欄はありません。スカラー操作は一単位で、手続きを呼ぶときは引数を使って固定の計時付き手続きを実行します。[Procedures](../FastLDMI/ServiceSteps/Procedures.lean) と [Dispatch](../FastLDMI/ServiceSteps/Dispatch.lean) が対応を定めます。
* [Effect](../FastLDMI/ServiceSteps/Effect.lean) が命令一つの応答と内部の操作列を同時に返します。[executeWord](../FastLDMI/ServiceSteps/Word.lean) は外側の処理、制御、境界操作、11種類のサービスを扱います。[exact_each](../FastLDMI/ServiceSteps/Equality.lean) は応答の列と料金の列の両方について、[試行と価格更新を展開した実行](Movement.md) との一致を証明します。
* [要求の準備と探索](Demand.md) はさらに内部を展開します。[enterDemand](../FastLDMI/ServiceSteps/FineResult.lean) はその実行から答えと操作列を取り出します。[enterWord](../FastLDMI/ServiceSteps/FineWord.lean) と [elaborate](../FastLDMI/ServiceSteps/Concrete.lean) はこの処理をすべての該当箇所で使います。各応答とその操作列をひとまとめにしたものをここではフレームと呼びます。

[Protected](../FastLDMI/ServiceSteps/Bounded.lean) は、元の探索が終了する場合、展開後も同じ実引数を持つ部分手続きの有限実行から、返り値と費用を得られることを示します。手続きの前に38操作があり、部分手続きの呼び出しとその本体が続きます。[GuardAudit](GuardAudit.md) はこの箇所を追加でたどり、主定理の証明が有限実行の補題を適用していることを確認します。

## 初期設定と反復

[初期設定](../FastLDMI/ServiceSteps/Header.lean) は所定の設定計算、ジャンプ、[87操作の復号](../FastLDMI/ServiceSteps/Controls.lean)、ジャンプと読出しからなります。[Markers](../FastLDMI/ServiceSteps/Markers.lean) は初期設定、要求の準備、解決、ページ操作を命令と実引数から認識します。[marker_stream](../FastLDMI/ServiceSteps/Decode.lean) がそれらの出現順を [Roster](Roster.md) 上の段階と照合します。

[Shape](../FastLDMI/ServiceSteps/Shape.lean) の制約を、実際に発行された各サービスについて証明します。次の表は、この照合で取り出す命令だけを示しています。印の更新、分岐、引数の受渡し、回答の処理などの操作も費用に含まれます。

| 呼び出し | 検出される順序 |
| --- | --- |
| 再構築、監視 | 初期設定が一度 |
| 一括検索 | 初期設定が一度、その後に準備と解決の組を1回以上 |
| ページの準備 | 開始、1回以上の展開、確定 |
| その他 | この表の対象命令は現れない |

各呼び出しで [展開後の料金と未使用分](../FastLDMI/ServiceSteps/Charges.lean) を加えると元の料金になります。[segments](../FastLDMI/ServiceSteps/Segments.lean) は、順序とこの料金を保つ呼び出しごとの分割が一意に決まることを証明します。反復回数を推定してから実費に代入する手順は不要です。

## 展開後の値と費用を読む

[Fine](../FastLDMI/ServiceSteps/Fine.lean) は準備と解決の内部にあるキャッシュ操作、探索の入力構築、最終の呼び出しを含みます。[lower_exact](../FastLDMI/ServiceSteps/FineCost.lean) は、二つの対象命令を展開した後に両方の命令が除去され、列の料金が保存されることを述べます。その他の名前付き手続きは各定義の基本操作に従って計時されます。[fine_each と fine_all](../FastLDMI/ServiceSteps/Itemization.lean) が各フレームの料金と全体の料金を結び付けます。

[Performs](../FastLDMI/ServiceSteps/Integrated.lean) は入力を実行して得た順序付き引数列を使い、返り値とフレーム列を一つの関係で定義します。任意に与えた候補列がその関係を満たすなら、出力もフレーム列も一意です。操作の列を `code l`、一つの操作を計時する関数を `fee` とすると、実際に上から抑える量は次の式です。

```lean
((ServiceSteps.code l).map (ServiceSteps.fee a test n x y)).sum
```

[Integrated.budget](../FastLDMI/ServiceSteps/Integrated.lean) は上記の和に各命令で使わなかった余裕の和を加えると、元の実行費用に等しいことを述べます。実行時に二通りの手続きを走らせる必要はありません。各フレームの料金は正です。[sublist_budget](../FastLDMI/ServiceSteps/Omissions.lean) と [strict](../FastLDMI/ServiceSteps/Bounded.lean) により、一つ以上のフレームを除いて順序を維持すると料金が厳密に減ります。同じ引数の繰り返しにも適用できます。

[transfer](../FastLDMI/ServiceSteps/Transfer.lean) により、定数と指数、解の最適性、不能時の結論をすべて保って主定理に組み込みます。費用の比較自体、証明用の履歴、Lean の簡約ステップに対する時間計測は実行アルゴリズムの一部に含めていません。

## 平坦な命令列に対する上界

[ServiceFees](ServiceFees.md) は、命令を基本操作と実引数を持つ呼び出しに分け、各呼び出しが返す費用の合計に基本操作の個数を足すと実行費用になることを示します。[unit_cost_D25W](../FastLDMI/Statement.lean) がその上界と、任意の真部分列の費用が厳密に小さいことを与えます。
