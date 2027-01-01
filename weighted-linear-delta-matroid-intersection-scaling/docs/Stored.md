# 命令に渡すキャッシュを有限なデータで表す

[主定理](../FastLDMI/Main.lean) の `FastLDMI.Saved.Evidence` は、同じ実行で発行した[命令列](Roster.md)に対する証明です。キャッシュには、呼び出せば行列や台集合を計算する保存済みの手続きも現れます。その手続きの生成元をたどると、初期データと固定した構成法からなる有限の記録が得られます。

## 何が一意に定まるか

[Evidence](../FastLDMI/Execution/Stored/Evidence.lean) の結論には次が含まれます。

* 元の実行が発行する列ごとに、[有限のデータを引数とする列](../FastLDMI/Execution/Stored/Script.lean) が存在します。これを同じ順で読み出すと元の列になり、各位置の費用が一致します。
* 時間付き実行と、その出力を返して各命令の費用の和が指定時間になる列の存在とは同値です。どの有効な列も同じ出力になり、費用が正の命令しか含みません。
* 証明中で選ぶ記録は複数あり得ます。どの記録を選んでも、[読み出した命令の列と個々の費用の列](../FastLDMI/Execution/Stored/Prices.lean) は完全に一致します。よって命令数は実行費用以下です。

## 幅と補助領域

公開要素数を \(n\)、左右の私有要素数を \(x,y\) として、
\(i=52n+50(x+y+2)+5\)、\(m=2i+2\)、\(p=8i+4\) と置きます。[Shape](../FastLDMI/Execution/Stored/Shape.lean) と [Capacity](../FastLDMI/Execution/Stored/Capacity.lean) から、各キャッシュのキー表と値表は \(p\) 行、次の列数で表せます。

\[
p+1=416n+400x+400y+845\le845(1+n+x+y).
\]

補助添字の個数は \(p(\lfloor\log_2 p\rfloor+1)\,2\gamma\) です。ここで \(\gamma\) は [fan](../FastLDMI/Global/Cache/Dimensions.lean) に \(64(4i+1)\) を渡した値です。これらの式はキャッシュに設けた表の寸法を表します。木の展開後のサイズや、全実行の空間計算量の上界を意味しません。

## どの値を使ったか

1. [Recipe](../FastLDMI/Execution/Stored/Recipe.lean) の葉には添字の並び、価格表、選んだ添字を置きます。内部節には実際の計画、側方の入力表、子の記録を置きます。子を選ぶ範囲は有限で、[子に進むと深さが減ります](../FastLDMI/Execution/Stored/Height.lean)。[origin_iff](../FastLDMI/Execution/Stored/Origin.lean) は、そのような記録の存在と [CellAudit.Born](../FastLDMI/CellAudit/Origin.lean) が同値であることを示します。
2. [記録による表現](../FastLDMI/Execution/Stored/Represent.lean) は自然数添字の表を有限の列だけで表します。[Fixed](../FastLDMI/Execution/Stored/Fixed.lean) では、生成元の条件が成り立つキャッシュと幅の上界が成り立つキャッシュが同じものであることを、格納操作の単射性で確認します。
3. [各要求への引継ぎ](../FastLDMI/Audit/Carry/Public.lean) を使い、入力ページから読み出した値が [watch と batch](../FastLDMI/Execution/Stored/Band.lean) で使われること、[更新命令](../FastLDMI/Execution/Stored/Arguments.lean) が選んだキャッシュを引数に取ることを示します。[反復内の検査](../FastLDMI/Execution/Stored/Cycle.lean) では問い合わせの準備と応答の前後を扱います。
4. [選択された実装](../FastLDMI/Execution/Stored/Selected.lean) に対し、補助問題の解法と補助添字の個数が初期設定の値に一致します。解法の引数に任意のプログラムを渡す欄はありません。以上を [carried](../FastLDMI/Execution/Stored/Support.lean) で実際に発行した列の全位置に適用します。

`Recipe.item` と `decode` は保存済みの値の数学的な意味を与えます。証明中に作った木を実行中に展開する必要はありません。すでに構成したデータを参照する操作と、新たに手続きを呼ぶ操作は[元の実行](Execution.md)でそれぞれ課金します。記録の列を調べて同値性や上の式を確かめる作業は、アルゴリズムの内部で行う判定には含めていません。

[命令の全引数をスカラーで記録する証明](Recording.md) では、保存された記録を含め、どの命令も有限な木で表せることを示します。個々の命令を二つの異なる料金で計上することはできません。
