# 呼出しごとの命令列と費用

[主定理](../FastLDMI/Main.lean) の `Roster.Ledger` は、[実行記録](../FastLDMI/Execution/Roster/Ledger.lean) に含まれる全ての手続き呼出しと、
実際の命令列を結びます。以下の名前は `FastLDMI.Roster` 内のものです。

## どの列を調べるか

* [Detailed](../FastLDMI/Execution/Roster/Detail.lean) は、結果と命令列の組がただ一つ存在すること、および時間付きの実行との双方向の同値を与えます。各命令の費用は正で、命令数は実行時間以下です。
* 命令の型 `Word m i K` は寸法と体から決まります。指定のサービスを実行する関数は、[手続き表](../FastLDMI/Execution/Roster/Table.lean) とその一致証明によって固定します。手続きの呼出しに費用を表す任意の自然数を付けることはできません。演算に必要な引数には探索中に作られたキャッシュも含まれます。
* [instructions](../FastLDMI/Execution/Roster/Lower.lean) は、この列の各命令を元の基本操作または時間付き式に戻して得る列が、元の実行記録に対して `Instructions` を満たすことを示します。
* [Calls](../FastLDMI/Execution/Roster/Calls.lean) は、各呼出しに対応するブロックを元の順序のまま取り出します。呼出しの費用を順に指定すると、その費用列に適合する切り分け方は一意です。ここで `services` は、サービス内の制御命令も残すフィルターです。

## 制御時間

[規則 Fits](../FastLDMI/Execution/Roster/Fits.lean) では命令の順序を検査し、ブロックの制御時間 \(c\) を上下から評価します。\(D\) は \(\varepsilon\) に対し機械を選ぶ際に決まる `a.val.degree` です。\(t\) は最初の試行を含む正の回数です。

| 呼出し | 段階の並び | 制御時間 \(c\) |
|---|---|---|
| prepare | start、expand を \(t\) 回、commit | \(12+15t\le c\le18+(50+5D)t\) |
| batch | setup の後で一連の五段階を \(t\) 回 | \(2+26t\le c,\quad c+53\le186t\) |
| watch、rebuild | setup、atom | \(1\) |
| その他 | atom | \(0\) |

batch の五段階は [trial](../FastLDMI/Execution/Roster/Phase.lean) の `ask`、`prepare`、`handoff`、`solve`、`reply` の順です。この表の時間は呼出しを制御する部分です。手続き本体の費用は別に足します。

[Balance](../FastLDMI/Execution/Roster/Balance.lean) は、全実行について次の式を与えます。

\[
r.\mathrm{cost}=\mathrm{otherTime}+\mathrm{countControls}+\mathrm{serviceTime}.
\]

左から順に、外側の命令と局所処理、呼出しの制御、指定された手続きの処理です。右辺の第2項と第3項の和は、元の実行に含まれる全サービスの時間の和に等しくなります。さらに

\[
\#\text{呼出し}\le\mathrm{countPhases}\le\mathrm{serviceTime},
\qquad
\mathrm{countControls}\le(50+5D)\,\mathrm{countPhases}.
\]

これらは同じ実行の命令を分類して得た式です。制御時間を漸近評価の余裕だけで処理する箇所はありません。

## 保存済みの呼出し

[有限な記録による表現](Stored.md) は、この列のうちキャッシュを扱う箇所で、遅延計算の生成元も提示します。記録の読出しで得た列は、このページの `Word` の列と要素ごとに等しくなります。

## 細分化した呼び出し

[比較定理](../FastLDMI/Movement/Coverage.lean)はこの11種類の各手続きについて、引数の型ごとに、元の返り値と[細分化した手続き](Movement.md)の返り値が一致することと、時間が増加しないことを保証します。[refine_stream](../FastLDMI/Movement/Time.lean) は見積もりの差を一つずつ加え、元の合計時間との等式を得ます。

## 検索の準備と解決を展開した実行

[ServiceSteps](ServiceSteps.md) は、初期設定と検索の反復の順序を確かめてから、各回の[準備と解決](Demand.md)を内側の命令に展開します。[実行の照合](../FastLDMI/ServiceSteps/Integrated.lean)で、応答と料金を各位置で比較し、展開後の料金と未使用分の総和が元の実行費用になることを証明します。[主定理](../FastLDMI/Main.lean)の同じ定数がこの操作列に適用されます。
