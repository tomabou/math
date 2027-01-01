# 実際に選ばれた行列表への適用

[FastLDMI.LiveTables](../FastLDMI/LiveTables.lean) の名前空間は `FastLDMI.Audit.LiveTables` です。[installed](../FastLDMI/Audit/LiveTables/Install.lean) は任意の `x : Global.Concrete.Parameters` に対し、既存の `CheckedTables.Installed x` から `Installed x` を導きます。同じ `x` の各表で [LiveMM](LiveMM.md) の実行を利用できます。`installed_iff` により追加の仮定は不要です。

| 射影 | 実引数と適用範囲 |
| --- | --- |
| `liveBase`, `liveTied` | `x.kernels` と `x.tied` の各 [Family](../FastLDMI/Audit/LiveTables/Family.lean)。通常の矩形積、細い積、表選択付き積、逆行列、掃き出し、主ピボット変換を含みます。 |
| `liveGrid` | 根で使う `x.menu`。同じ増大率と費用関数を引き継ぎ、[grid_exact](../FastLDMI/Audit/LiveTables/Grid.lean) で実際の `Platter.Grid.run` の返り値と時間を照合します。 |
| `liveOrdinary` | [Search](../FastLDMI/Audit/LiveTables/Search.lean) の両方の探索表。広い探索の各領域の列とポインタ、疎な探索の追加の積、および両方の [Package](../FastLDMI/Audit/LiveTables/Tile.lean) にある各レベルの表と `Family` を含みます。 |

## 同じ定数での置換と追加の上界

[Rectangular](../FastLDMI/Audit/LiveTables/Product.lean) と [Core](../FastLDMI/Audit/LiveTables/Core.lean) は、元の上限、指数、係数変換費の下限を同じ定数で与えます。証明は呼出しの `MM.Result` 全体の等式を使います。

さらに `Family` の末尾で `LiveMM.Checked` も得られます。ここで増やすのはこの追加の保証に使う解析定数だけです。$t=9/4+\varepsilon$、$N=\max(m,n)+1$ とすると、一般化逆行列の時間は $BN^t$ 以下です。ゼロ行列にこの上界と入力値によらない時間の式を適用すれば、共通部分 $\mathrm{recCost}+27h$ にも同じ上界が成立します。ゼロ行列は証明にだけ現れます。

ランク情報の報告と非圧縮の主ピボット変換では、零詰め後の辺長 $L\le 2N$ に対し、積を二つと高々 $1000L^2$ の追加処理を許せば十分です。正方形の範囲で一回の積は $SL^t$ 以下です。[Core.budget_bound](../FastLDMI/Audit/LiveTables/Budget.lean) はこの二種を含める共通定数を $B+(2S+1000)2^t$ とします。すでに選ばれた表に再度 `MM.Realizes` を要求することはありません。

## 表の選択と縦長の積

[Core.selected と Grid.selected](../FastLDMI/Audit/LiveTables/Choices.lean) では、二つの異なる整数比較手順の記録を使います。計算した添字で実際に選ばれた表を読み、その積の係数変換費と比較記録の長さを同じ支払いに含めます。記録への書出しは証明用の観測です。手順の分岐は整数比較で決まります。

[Core.panels](../FastLDMI/Audit/LiveTables/Panels.lean) は $n\times m$ と $m\times p$ の積で、$b=\max(1,m,p)$ とし、$\lfloor n/b\rfloor+1$ 個のブロックを処理します。外側の準備、切出し、行参照の結合等を `rowsCost` として分離し、各ブロックに対して表の選択と係数変換の下限、表選択付き積の上限を適用します。空の入力や全て零詰めの末尾ブロックでもこの回数を保ちます。
