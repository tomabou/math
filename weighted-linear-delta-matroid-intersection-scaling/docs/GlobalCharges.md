# 計算済みの値を共有する箇所の費用

`import FastLDMI.GlobalCharges`。補題の名前空間は `FastLDMI.Audit.GlobalCharges`。

## 初期化と制御値

[shared](../FastLDMI/Audit/GlobalCharges/Shared.lean) は、寸法と設定を計算した一回の実行から制御手続きを作る。その手続きは命令表が参照する `Program.selected` と一致し、同じ手続きから作った記憶・実行インターフェースは `Program.pages` と一致する。任意の入力で `Program.Physical` の費用は、この初期化の操作数に一回の制御移行と本体の実費を足したものになる。

上位の再構築・監視・一括処理には [ListingErase](ListingErase.md) の `installed_header` がある。残る更新については [lift_charge](../FastLDMI/Audit/GlobalCharges/Update.lean) が、制御値の計算 `p` を含む `writeLift` の結果は `p.val` を渡した継続と一致し、費用がちょうど `p.time + 1` だけ増えることを示す。

## 子の選択

[Counts](../FastLDMI/Audit/GlobalCharges/Counts.lean) と [Hub](../FastLDMI/Audit/GlobalCharges/Hub.lean) の `start_choice`、`start_bill` が、添字の列挙、親ごとの集計、子の列挙、最大の子の選択を [元の start](../FastLDMI/Global/Slate/Start.lean) に接続する。軸の長さを $n$、対象を列挙したリストの長さを $a$、子のリストの長さを $b$ とすると、`finalize` を呼ぶまでに $32+70n+25a+26b$ 単位を使う。これは各走査から導いた等式で、実行に必要な入力に $a,b$ を追加しない。

## 一つの列計算から複数の出力を得る部分

[Columns](../FastLDMI/Audit/GlobalCharges/Columns.lean) の `column_order`、`column_bill` と `leaf_bill` は [元の leaf](../FastLDMI/Global/Delivery/Leaf.lean) に関する等式である。列数を $w$、直接書き換える行リストの長さを $k$、補正項の個数を $b$、第 $j$ 列に対する `core` の実費を $c_j$ とすると、費用は

$$21+\sum_j(c_j+10)+k(18+14w)+b(22+14w).$$

[Views](../FastLDMI/Audit/GlobalCharges/Views.lean) の `no_repetition` と `signal_matches` により各列の呼出しは一度で済む。直接上書きする値と補正係数はその返り値から読む。`lift_view`、`projected`、`image_view`、`act_view` は計算済みの行と補正項が表す値を仕様と照合する。`leaf` 自体は補正後の行列全体を書き出さない。補正を含むブロック全体の処理には [applyBlock](../FastLDMI/Global/Delivery/Main.lean) を使い、`block_columns` がその費用上界と列ごとの結果を結ぶ。
