# 局所計算を実行した命令列による照合

主定理で得る `r.Accounted J` の `expansion` は、[操作列](../FastLDMI/Execution/Full/Record.lean) に残るすべての `calc q` をさらに展開できることを述べます。[Operational.expanded](../FastLDMI/Execution/Boundary/Operational.lean) は、実行規則から得た出所と選択済みの手続きを使って、この性質を導きます。実行の成否を判定する時にこの性質を仮定する箇所はありません。

## 一つの局所計算

[Expand](../FastLDMI/Execution/Boundary/Expand.lean) には26通りの規則があります。各規則が、同じ引数を元の局所処理と展開用のコードに渡します。[available](../FastLDMI/Execution/Boundary/Correct.lean) は元の処理の全場合が覆われていることを示します。`Expand.same` は、許された展開ごとに次の二つの等式を同時に保証します。

```lean
x.value = q.val
elapsed p x.tape = q.time
```

[Script](../FastLDMI/Execution/Boundary/Script.lean) の `seq` は先行命令の値を継続に渡し、保存操作を挟んで両方の命令列をつなぎます。`choose` は選んだ分岐だけを実行します。`sweep` は各反復で継続判定と添字取得を行い、本体の後に一要素の書き込みと添字更新を行います。末尾に達したときも一度の判定を行います。[対応定理](../FastLDMI/Execution/Boundary/Table.lean) は、これが集計に使った訪問費用と一致することを示します。

例えば [sumPrices](../FastLDMI/Execution/Boundary/Move.lean) は双対価格表の更新です。一位置につき、二回の読み出しが各3単位、二つの中間結果の保存が各1単位、加算が3単位です。走査の4単位を合わせると一位置15単位です。表の準備と末尾の判定に合わせて4単位を使います。

[Profiles](../FastLDMI/Execution/Boundary/Profiles.lean) は、次の五つの表について、時間だけでなく一反復内の基本操作の順序まで特定します。$d$ はそれぞれの表の長さです。

| 表の作成 | 合計時間 |
| --- | --- |
| 双対価格の更新 | $4+15d$ |
| 二等分二回と補正による重みの復号 | $4+19d$ |
| 印のリセット | $4+11d$ |
| 印を使った作業重みの再計算 | $4+25d$ |
| 端点の初期価格 | $4+12d$ |

[Method](../FastLDMI/Execution/Boundary/Method.lean) は局所処理の中から実行する下位手続きの種類と引数を定めます。例えばピボット変換の引数は行列と添字マスクです。選ばれたプログラムの行列演算を呼び出し、戻り値と時間を取得します。この命令に費用欄はありません。行列演算側の証明は [Field.md](Field.md) と [行列演算の実装](../FastLDMI/MM/README.md) でたどれます。

| 処理 | 定義と照合のファイル |
| --- | --- |
| 初期ページ、表現行列、距離表 | [Boot](../FastLDMI/Execution/Boundary/Boot.lean)、[Memory](../FastLDMI/Execution/Boundary/Memory.lean) |
| ページの読取・記録と終了時のマスク | [Page](../FastLDMI/Execution/Boundary/Page.lean) |
| リセットとピボット変換のための添字表 | [Reset](../FastLDMI/Execution/Boundary/Reset.lean)、[Pivot](../FastLDMI/Execution/Boundary/Pivot.lean) |
| 探索に使う要素、印、価格の表 | [Renew](../FastLDMI/Execution/Boundary/Renew.lean)、[Install](../FastLDMI/Execution/Boundary/Install.lean) |
| 探索と結果に応じた分岐 | [Panel](../FastLDMI/Execution/Boundary/Panel.lean)、[Consume](../FastLDMI/Execution/Boundary/Consume.lean) |
| 要求の引数の構築 | [Requests](../FastLDMI/Execution/Boundary/Requests.lean) |
| 価格、キャッシュ、結果の書き戻し | [Move](../FastLDMI/Execution/Boundary/Move.lean)、[Write](../FastLDMI/Execution/Boundary/Write.lean) |

## 全実行

[Block](../FastLDMI/Execution/Boundary/Block.lean) は元の操作ごとに展開後の区間を指定し、[Replay](../FastLDMI/Execution/Boundary/Replay.lean) はそれらを実行順につなぎます。[Invoice](../FastLDMI/Execution/Boundary/Certificate.lean) は以下を証明します。

* すべての局所計算について、展開後の列にその[連続区間](../FastLDMI/Execution/Boundary/Parts.lean) が存在し、値と時間の両方が一致します。
* 元の基本命令、さらに [11種類のサービス呼び出し](../FastLDMI/Audit/CallTree/Services.lean) は、それぞれ同じ順序で保存されます。サービスの記録には実際の入力、結果、実行時間、その三者を結ぶ実行証明があります。
* 合計時間は展開前後で同じです。展開後は基本操作の個数、局所計算に含まれる下位手続きの時間、サービス呼び出しの時間の和になります。

[Funded](../FastLDMI/Execution/Boundary/Funded.lean) は、展開後の各命令が消費する時間と、これらを合計した下界を証明します。下位手続きについては[本体の先頭などの操作](../FastLDMI/Execution/Boundary/Lower.lean) を数え、[実際に設定した探索と更新](../FastLDMI/Execution/Boundary/Installed.lean) を照合します。例えば検査用の呼び出し `probe` は、`DTree.Root.detect` の実行費用のほかに9単位を要します。呼び出しに許された上限を実際の消費時間として使う箇所はありません。

以上の対応は、主定理で一意に定まる元の実行記録について成り立ちます。検証用の展開は存在を示し、どの適合する展開に対しても上記の等式を証明します。

[手続き内部の命令列](Subcalls.md) では、以上の列に残っていたサービスをさらに展開し、基本命令の個数と時間モナド計算の合計から同じ費用を得ます。
