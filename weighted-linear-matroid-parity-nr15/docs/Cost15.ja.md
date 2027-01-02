# 基本操作と実行費用の検査

[主定理](../NR15.lean) `NR15.weighted_linear_matroid_parity` は、体 $F$ と $\varepsilon>0$ を固定すると、一つの `Flow` と定数 $C,d$ がすべての入力で使えることを述べる。$r$ 行 $n$ 列、$p=n/2$ 対のとき、正の寸法での費用は

$$
 C n r^{3/2+\varepsilon} L(n+r)^d L(W),\qquad
 L(x)=\lfloor\log_2(x+2)\rfloor
$$

以下である。$W$ は全重みの絶対値の上界で、プログラムには渡さない。[Digit/Budget.lean](../NR15/Digit/Budget.lean) の `prepare_count` が実際の入力から桁数を求める費用を含める。行数か列数が零なら既定値が偽の表を時間 $C$ 以内で返す。

[実行時間を分解した補助定理](../Execution15.lean) `NR15.weighted_parity_execution` では、対分けに合わせて列を並べる時間を $a$、探索時間を $s$、探索後の読取り加算額を $q$ として、総時間が
$a+s+8+m(q+4)$ に等しい。$m$ は行数が正なら $p$、零なら $0$。書出しの各回は読取り $1+q$、書込み $1$、ループ制御 $2$ で、元の対番号順のブール配列が得られる。対応する補題は [Paired.charged_arrange](../NR53/TieLabPairRun.lean) と [Flow.materialize_run](../NR53/TieLabOutputTime.lean) である。以下では旧ライブラリの宣言名の先頭の `NR53.` を省く。

## 何を一回と数えるか

[Machine.lean](../NR53/Machine.lean) の `Code F X Y` は有限な構文で、`Code.run` が値と時間を返す。料金は単位コストの算術・比較モデルに従う。

| 操作 | 費用 |
| --- | --- |
| 固定定数の読出し、体の加減乗算、体要素一個の零判定 | 各 1 |
| 符号付き整数の加減、大小比較、自然数倍、2 による除算 | 各 1 |
| 自然数の加減乗算、等号・大小比較 | 各 1 |
| 体の除算、自然数の商と剰余 | 除数の零判定に 1、非零ならさらに 1 |
| 整数 $z$ の非負部分 $\max(0,z)$ を自然数にする `clip` | 3 |
| 一様な既定値の表の作成、単一セルの読取り・書込み | 各 1。読取りには後述の加算がある |

組の構成と射影は配線として扱い、両成分を計算する費用を足す。分岐は判定の計算、分岐の 1、選ばれた枝の計算を合計する。`iterations` は各回の本体の費用を $t_i$ とすると $1+\sum_i(t_i+2)$。`descend` は子への入力準備、再帰実行、結果の合成、反復・深さの制御を含む。

[Fixed](../NR53/Fixed.lean) は一様な定数時間の `Code` の存在を、[Paid](../NR53/Paid.lean) は一つの `Code` と定数 $B$ で全 $i$ に対して入力 $a(i)$ から $f(i)$ を時間 $B T(i)$ 以内に計算できることを要求する。$i$ に含まれる数学的な証人や証明は実行用の引数ではない。任意の関数に料金を指定して実行する命令はない。

## 表を読んだ時に発生する費用

表 `Mem X` は既定値を持ち、`store` の前後の版を参照できる。表の要素が表なら、一回の読取りで得るのは内側の表への参照である。内容を使うにはさらにセルを読む。

[Flow.run](../NR53/DelayFlow.lean) は値、時間、後続の読取りの加算額 `extra`、額が十分であるという条件 `valid` を返す。開始時の加算額を $q$ とする。

- 通常の `Code` は単価 $1+q$ で動く。[Scope.reads](../NR53/ViewCert.lean) によると基本時間 $t$ に対し、値は同じで時間は $t+jq$ となるような $j\le t$ が存在する。
- `Code.scope` は [Chip](../NR53/ViewKernel.lean) で局所表の各成分を計算する。例えば、費用 $b$ の式を $w$ 項足す `total` の料金は $2+w(b+3)$。式全体の料金を $b'$ とすると、本体と返却用のコピーには単価 $(1+q)(1+b')$ を使う。[Scope.invoke](../NR53/ViewReturn.lean) がこれを定める。
- 後続でも使う `Flow.install` はスカラー列と参照列を指定範囲でコピーし、両方の費用と 4 を加える。一項の計算用に $b$ を確保すると以後の単価は $1+\max(q,b)$。`ReadRecipe.ref` が返す参照は、その手順内で別の `Code` の入力にはできない。局所用の `Flow.inside` は元の表も使えるため、本体と返却用のコピーに単価 $(1+q)(1+b)$ を適用する。

[ReadRecipe.Fits](../NR53/DelayRecipe.lean) は入れ子の表にも全添字での費用の裏付けを求める。[Fits.covered](../NR53/InitLabReadCover.lean) が読取り時の充足を、[ReadAudit.installed](../NR53/InitLabReadInstall.lean) と [ReadAudit.local_read](../NR53/InitLabReadInside.lean) が実際の表の準備と読取りを検証する。`valid` は証明義務であり、実行中にその真偽で分岐する機能はない。`Flow.Returns` は初期加算額 $0$ でこの条件を要求する。[Flow.Returns.audited](../NR53/InitLabReadAudit.lean) は実行された枝とループの各回について [Flow.Audited](../NR53/InitLabReadTrace.lean) を導く。

[Paced](../NR53/DelayPaced.lean) は一つの `Flow` と定数 $B,D$ で、$q\le K$ かつ $D Q(i)\le K$ なら結果が正しく、`valid` が成立し、次の加算額が $K$ 以下、時間が $B T(i)(1+K)$ 以下となることを証明する。$K$ は証明に使う上界である。

補助検査として [Chip.metered_entry](../NR53/OperationAudit.lean) は各式を基本命令で実現して読取り単価に収める。[Flow.reserve_change](../NR53/ReadReserve.lean) は $q$ を $\max(q,k)$ に増やしても値と `valid` の真偽は変わらず、総時間が元の $1+k$ 倍以下となることを示す。

## 基本操作の規則から総費用を再現する

[Elementary15.lean](../Elementary15.lean) は、旧版の評価関数で得た実行時間を基本操作の規則で検証し直す。`NR15.weighted_linear_matroid_parity_elementary` の実行条件は

$$\exists b,\quad \operatorname{Run}(p,0,x,y,t,b)$$

である。$p$ はプログラム、$x$ は入力、$y$ は出力、$t$ は課金した基本操作数、$b$ は実行後の読取りの加算額を表す。`Exec`、`Read`、`Run` の導出規則には、元の評価関数を呼び出して結果と料金を得る規則はない。各規則の前提に部分計算の導出を与える。

1. [Exec](../Elementary15/Rules.lean) は通常のプログラム `Code` に対する規則である。組の形成には両成分の費用が必要で、分岐には条件と選ばれた側だけの導出を要求する。`loop` の初期費用は 1、次の反復の費用は本体の費用に 2 を加えた値になる。`halveLoop` は停止時に 3、継続時には本体と再帰呼出しの費用に 4 を加算する。再帰呼出しの `node` 規則では、親の準備で決めた子の個数について、子の入力の準備、再帰実行、結果の合成を順に導出する。初期状態と各回の出力から次の入力が決まる。状態列と部分和は導出を記述する証人である。
2. `Exec.scope` は任意の三つの添字について、局所表の一項を計算する基本操作の導出と、読取りを含むその費用の上界を要求する。本体と境界コピーは同じ増額後の単価を使う。[Scope15.lean](../Scope15.lean) の `NoScope` により、項の計算と境界コピーのプログラムは自身の中に `scope` を含まない。[Code.lean](../Elementary15/Code.lean) と [Sound.lean](../Elementary15/Sound.lean) が、単価 1 以上で元の `metered` の計算とこの導出との双方向の対応を与える。
3. [Read](../Elementary15/Recipe.lean) は遅延表の読取りを導出する。`array` の場合は内側のどの添字でも一回の読取りとその評価が枠に収まることを要求する。`covered_iff_read` は、単価 $q\geq 1$ のとき `Covered` と「時間 $t$ の読取りの導出が存在し $q+t\leq k$ となる」の同値、`read_unit` は単価 1 での判定と宣言した予算の同値を表す。
4. [Run](../Elementary15/Flow.lean) の `install` では、保持する二つの入力をコピーする仕事をそれぞれ `Exec` に戻し、以後の読取りには新しい予算と以前の加算額の大きい方を使う。`inside` は宣言した予算が十分であることと、実際の単価でも読み出せることを同時に要求する。両方を示すのは同じ項の費用の二通りの評価であり、実行時に二度計算する必要はない。
5. [Exact.lean](../Elementary15/Exact.lean) の `run_iff` は、`Run p q x y t b` が元の `p.run q x = ⟨y,t,b,True⟩` と同値であることを示す。`Run.unique` は出力、時間、出口の加算額の一意性を示す。特に最初の追加料金が 0 なら `returns_iff` で主定理の `Returns` と一致する。

この費用は、必要な仕事を行えるだけの料金を各読取りに確保する上界である。遅延表で添字の候補をすべて列挙して作成する費用は仮定しない。どの添字を選んでも支払えることを全称量化し、実行が通った読取りごとにその枠を支払う。

## 行列演算と比較をどこで払うか

[FastProduct.lean](../NR53/FastProduct.lean) の `square_product` と `thin_product` は、外寸 $h>0$、内寸 $b$ の二行列を掛ける `Code` を与える。任意の固定 $\delta>0$ で、前者は $b\le h$ のとき $O(h^{9/4+\delta})$、後者は $b\le\lceil\sqrt h\rceil$ のとき $O(h^{2+\delta})$。[Elim.paid_eliminate](../NR53/FastElimination.lean) は積の費用評価から掃き出しの `Paid` を導く。

新しい [NR15.Rect.pay_multiply](../NR15/Matrix/Multiply.lean) は実行時の尺度 $u>0$ に対し、行数・列数・内寸をそれぞれ $u^a,u^b,u^c$ で抑えた場合を扱う。[TensorRule.from_exponents](../NR15/Matrix/Exponent.lean) は $U(a,b,c)<s$ から固定の乗算公式を取り出す。ここで $U$ は [Rectangle/Model.lean](../OAI/LinearAlgebra/MatrixExponent/Rectangle/Model.lean) にある三辺の指数に対する上界である。整数係数の恒等式を体に移すので標数の制限はない。係数表と有限和は [Formula.lean](../NR15/Matrix/Formula.lean) の `coeff_fixed` と `linear_fixed` が基本操作に展開する。寸法と入力の取得、余白への零の補充、再帰と出力範囲の切出しを含め、所要時間は $u^s$、$u$、および入力の準備を覆う予算 $T$ の定数倍に収まる。

体に対する比較は一要素の零判定であり、配列・行列・集合をまとめて比較する命令はない。例えば、[PageSparseCompact.lean](../NR53/PageSparseCompact.lean) の `same_rows` は比較する座標の範囲を正当化し、`paid_end` は両方の値を一位置ずつ読む走査を計上する。ビット列の分類では、候補が $a$ 個のとき [Refine.bounded と Refine.fresh](../NR53/Labels.lean) が代表番号を $a$ 未満、次の 1 ビットを含む一時キーを $2a$ 未満に抑える。[Refine.paid](../NR53/LabelCode.lean) が桁ごとの反復に課金する。

## 整数演算の点検範囲

[整数演算の用途一覧](IntegerUses15.tsv) は主定理から到達する同梱宣言について、`Code` の `times`、`quot`、`rem`、`scale`、`half`、`clip`、`halveLoop` と、最初の六つに対応する `Fixed` の補題への直接参照を調べたもの。[ProofTrace15.lean](../ProofTrace15.lean) を `NR15_INTEGERS=1` で実行し、[照合スクリプト](../scripts/check-integers15.py) で確認するのは参照先・参照元・モジュールの 3 列である。宣言ごとに同じ命令への参照を 1 件とし、Lean が生成した宣言も含める。`Code` が 79 件、`Fixed` が 962 件で、合計 1,041 件。実行回数とは異なる。

後ろの 2 列はソースを読んで付けた説明である。例えば [Shift.Task](../NR15/Tier/ShiftTask.lean) の重みの倍率は行数から定まり、各対に適用する。[RqClock.lean](../NR15/Tier/RqClock.lean) の `ticket_paid` は時刻 $t$ を各二進幅の倍数へ切り下げて足す。除数は $\min(2^j,t+1)$ までしか増やさず、`capped_term` と `capped_next` が元の式と同じ結果を保証する。

点検した構成で、入力長とともに増える個数の値を一整数に詰めて一括演算・比較する箇所は見つからなかった。用途の説明はソース調査の記録であり、Lean が証明する費用上界とは区別する。言語全体で任意の符号化を排除する定理、ビット計算量、語長の制約、実機上で表の旧版を維持する費用は保証範囲に含めない。

### 同点の決め方を表す大きな整数

数学的な順序を選ぶ証明には二種類の大きな整数が現れる。どちらも処理結果が従う順序を記述するために用いる。

* [Study.Radix.key](../NR15/Tier/StudyPrice.lean) は、元の費用の和に順位による同点処理を組み込む。[Radix.earlier](../NR15/Tier/StudyOrder.lean) は、これを大小比較した結果を、元の費用の比較と、同額ならば対称差の中で最大順位の対がどちらに属すか、という条件で特徴付ける。[Endpoint.extract](../NR15/Tier/StudyExtract.lean) は得られたラベル列の正当性の証明にこの順序を使う。プログラムの出力はラベルごとに対の番号を列挙した表である。
* [Exterior.perturb](../NR15/Tier/Perturb.lean) は三進の桁を付けて同点を分離する。`strict_refinement` で、必要な加法性を持つ順序の存在を得る。[FullProfile](../NR15/Tier/FullProfile.lean) と [Padding](../NR15/Tier/Padding.lean) でその存在を使う。[実行時の優先度](../NR15/Tier/Priorities.lean) の計算では、対番号のリストから重複を除き、[price](../NR15/Tier/TableCode.lean) を 0 から一項ずつ引く。各項はスコアの負値または 0 であり、結果が重複を除いた集合のスコアになることを `listValue_eq` が示す。[paid_priorities](../NR15/Tier/PriceCost.lean) がその仕事を計上する。

順位を表すデータの比較には [MergeIds](../NR15/Flag/MergeIds.lean) の順列や逆引き表を使う。旧版の [ReserveOrdinal](../NR53/ReserveOrdinal.lean) の `paid_ordinal` は、基数の二乗未満の位置を二桁に分けて安定整列する費用を計上する。別の手続きである [SparseKeysRun](../NR53/SparseKeysRun.lean) の `paid_ranks` は二進の各桁を順に処理する。重みの各桁を個別に扱う手続きは [DigitTable](../NR53/DigitTable.lean) にある。

[Ghost15.lean](../Ghost15.lean) は、`import NR15` が読み込む全ての `NR15` モジュールの宣言から、この二種類の補助数と対応する補題の名前を直接参照する箇所を抽出する。数学的な値を定義した内部の宣言と、その外部からの参照を区別する。外部で直接参照する 13 宣言のうち 10 件は証明・命題に関するもの、残りは `Published` の消去規則など 3 件である。消去規則では戻り値が任意の型を取り得るため、補助数が出現するのは証明を引数とする箇所の型注記内だけであることまで確認する。この検査はコンパイル後の宣言に残る名前を調べる。異なる名前での符号化や間接的なデータ取得をすべて排除するものではない。
