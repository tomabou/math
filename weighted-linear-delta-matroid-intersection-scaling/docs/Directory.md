# 辞書の実行と償却費用

[DirectoryAudit.lean](../FastLDMI/DirectoryAudit.lean) をインポートします。以下の補題は `FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct` 内にあります。

## 実行

[step](../FastLDMI/Execution/Directory/Update.lean) は現在の表と更新回数を受け取り、次の状態、必要なら検索結果、実行した基本操作の列を返します。操作は追加 `add`、結合 `fuse`、検索 `find` の三つです。残高はこの手続きの引数に含まれません。

* [追加](../FastLDMI/Execution/Directory/Control.lean) と [結合](../FastLDMI/Execution/Directory/Merge.lean) では、リストの先頭、個々の名前、クラス番号を処理します。[rewriteAll_ok](../FastLDMI/Execution/Directory/Spread.lean) は各セルでの置き換えを含めた費用と結果を照合します。
* [検索](../FastLDMI/Execution/Directory/Query.lean) では、[points](../FastLDMI/Execution/Directory/Points.lean) が先頭から候補を調べながら個数を数えます。次に [buckets](../FastLDMI/Execution/Directory/Bucket.lean) が各候補列の [必要な範囲](../FastLDMI/Execution/Directory/Prefix.lean) を調べます。所属を調べて現在の最大値を更新する操作を繰り返します。[fold_eq](../FastLDMI/Execution/Directory/Fold.lean) はその答えが集合上の選択の仕様に一致することを示します。`query_exact` は検索の答えと費用の両方についての等式です。
* [開始](../FastLDMI/Execution/Directory/Start.lean) と [再構築](../FastLDMI/Execution/Directory/Reset.lean) は値の残っている作業領域でも使えます。[clear_exact](../FastLDMI/Execution/Directory/Clear.lean)、[fill_exact](../FastLDMI/Execution/Directory/Fill.lean)、[flatten_exact](../FastLDMI/Execution/Directory/Flatten.lean) は各添字を処理した結果と時間を示します。[after_ok](../FastLDMI/Execution/Directory/After.lean) は更新回数の加算、判定、必要な再構築を含めて費用を照合します。

## 償却の等式

`account` は本体が使う [辞書](../FastLDMI/Blocking/Pipe/Tier/LiteCredit.lean) で同じ命令を実行します。更新前後の残高を $p,p'$、`step` の基本操作の個数を $e$、`account` の計上額を $b$ とします。[step_balance](../FastLDMI/Execution/Directory/Balance.lean) は実行後の状態と返答の一致、および

$$
 b = \max(0,e+p'-p)
$$

を証明します。Lean では自然数の切り捨て減算を用います。[minimal](../FastLDMI/Execution/Directory/Sequence.lean) は任意の自然数 $j$ について $b\le j\iff e+p'\le j+p$ を示します。従ってこの計上額は実行と前後の残高から一意に定まります。

一回の再構築で、それまでに蓄えた残高を消費できます。[cancels](../FastLDMI/Execution/Directory/Covered.lean) では、同じ辞書を引き継ぐ任意の命令列で、各段の状態と返答が一致し、中間残高が相殺されます。

[fresh](../FastLDMI/Execution/Directory/Public.lean) は初期化を含む定理です。初期残高は零です。任意の長さ $k$ の命令列、任意の作業領域について

$$
 \#\text{基本操作}+p_{\rm end}
 \le b_{\rm init}+\sum_{i=1}^{k} b_i
 \le 200(\texttt{d.axis.len}+1)+512k\cdot\texttt{q.term}.
$$

最終残高が残っても左の不等式は成り立ちます。ここで数える基本操作は辞書の内部に属します。呼び出す側の分岐や引数の受け渡しはそれぞれの手続きで計上します。辞書を次の段まで引き継ぐための証明は [TIER.md](TIER.md) にあります。
