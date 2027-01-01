# 探索と幅計算に使う二等分

[FastLDMI.HalfAudit](../FastLDMI/HalfAudit.lean) は、時間候補の整列と検査、共通移動・個別移動の幅を求める商について、**非負の偶数だけを正確に二等分できれば、元と同じ値が同じ費用で得られる**ことを示します。以下の短い補題名は `FastLDMI.HalfAudit` のものです。

[Exact](../FastLDMI/Audit/HalfAudit/Exact.lean) は二等分命令を表す関数 $h$ に

$$
   k\in\mathbb Z,\quad 0\le k \quad\Longrightarrow\quad h(2k)=\langle k,1\rangle
$$

のみを求めます。第 2 成分は一回の基本算術の費用です。奇数や負数での返却値と費用には一切条件を付けません。証明はこの条件を満たす任意の $h$ を扱います。実行時の偶奇判定や割り切れることを調べるループは追加しません。

## 時間候補を取り出すまで

[search_local](../FastLDMI/Audit/HalfAudit/Search.lean) は、選ばれた行 $F$ と列 $L$ について

$$
  i\in F,\qquad j\in L,\qquad 0\le q_i+q_j
$$

を満たす座標でだけキー計算と検査の値・費用が一致すれば、`Gliding.Tourney.search` の値と総費用も一致すると示します。

1. [Heap](../FastLDMI/Audit/HalfAudit/Heap.lean) の `Enclosed` は先頭候補、左右の部分木、残った行の全要素について座標の条件を保持します。`agree_join` と `agree_pop` が比較、併合、最小候補の取り出しを扱います。
2. [Build](../FastLDMI/Audit/HalfAudit/Build.lean) の `agree_plant` は行列の添字の選択と整列、残す行範囲の決定、再帰的な分割からヒープの構築までをつなぎます。`agree_discover` は先頭を反復して調べるループを追います。
3. [Alarm](../FastLDMI/Audit/HalfAudit/Alarm.lean) の `weigh_exact` は、二等分する分岐で両軸の速度が $-1$ であり、`Flow.live` により二価格の偶奇が同じことを使います。各価格が負でも和は非負かつ偶数です。検査内のキー再計算には `compare_exact` を使います。
4. `schedule_open` は [元の処理](../FastLDMI/Window/Alarm/Stop.lean) と同じ開始条件 `Open` の下で、係数計算、上限の設定、探索を含めた `Alarm.schedule` の返却値と費用の一致を示します。体の零判定にも [StrictScalars](StrictScalars.md) で扱う一要素の判定を使います。

## 応答の幅を計算する二箇所

移動の経過時間 $l$ は上限 $2k$ に達するか、同じ頂点にある二終端の余裕に一致します。後者は料金が偶数で終端価格の偶奇が一致するため、やはり偶数です。前者には上限の正確な二倍という関係を直接使います。

* [common_iff](../FastLDMI/Audit/HalfAudit/Width.lean) は `Ruler.task` の試行ごとの二等分を置き換えます。`attempt_exact` は実際の `Ferry.launch` の応答を使い、`seek_exact` が倍増探索の全中間試行を扱います。上限の計算と最終的な幅の配列への書込みも元と同じです。
* [individual_iff](../FastLDMI/Audit/HalfAudit/Ship.lean) は `Ship.individual` の個別試行の二等分を置き換えます。`sample_exact` は選ばれた各頂点で `Ship.ask` の応答が存在することから適用を始めます。`individual_exact` は選択外の頂点を含む配列全体を扱います。

両方とも、合法な呼出しについて任意の出力配列・任意の時間で元の実行関係との同値を示します。時間候補の探索と幅の変換の二つは個別に置換を証明しています。全プログラムを一括で別言語に変換する定理までは含みません。とくに [符号付き価格そのものの偶奇](Parity.md) を求める `Pulse.parity` と添字の商・余りは、引き続き元の計算モデルによります。

```lean
import FastLDMI.HalfAudit

#print axioms FastLDMI.HalfAudit.search_local
#print axioms FastLDMI.HalfAudit.schedule_open
#print axioms FastLDMI.HalfAudit.common_iff
#print axioms FastLDMI.HalfAudit.individual_iff
```
