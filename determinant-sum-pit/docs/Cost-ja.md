# コスト付き疑似コードと Lean の対応

## 実行記録

主定理の [`Code` と `Outcome`](../../edmonds-coefficient-rank/ModelMachine.lean) では、配列は参照で渡す。成分の取得、成分一つの書き込み、体の四則演算と零判定、添字の基本演算を数える。複合添字の比較は積とオプションを成分に分解する。自然数リテラル $k$ の構成にも $k+1$ を課す。配列を作る命令 `tab` では、添字幅を $w$ とすると、各位置 $i$ での本体の実行記録 $r_i$ から三つの量を同時に得る。

$$
\operatorname{value}(i)=r_i.\operatorname{value},\qquad
\operatorname{steps}=1+\sum_i(r_i.\operatorname{steps}+w+2),\qquad
\operatorname{peak}=\max_i r_i.\operatorname{peak}.
$$

空配列のピークは $0$。行列は添字対を使って同じ方法で構成する。算術命令のピークにはオペランドと結果が入る。`Cert` は [コードを構成する関数とその証明](../../edmonds-coefficient-rank/ModelBackend.lean) を一緒に持つ。証明側で用いる行列のランク、行列式、多項式の等式を直接答える命令は存在しない。

## 主ループ

$s,d$ が決まった時点で、二つの共通中心探索用のデータを選ぶ。単独の行列束には幅 $d$ と次数 $1$、直和には幅 $ds$ と次数 $sd\ell$ を使う。$\ell=\lfloor\log_2s\rfloor$ とし、$s=0$ では $0$ とする。以下の $L$ は直和用の支持上限である。`scan` は全候補について本体を実行し、最初の成功を記録する。成功後の候補の費用も上界に含まれる。

~~~text
PIT(q)
    (Q₁, Q₂, g, J) ← Startup.run(m, n)
    p ← pad(q)
    Γ ← grid(g)
    for j in Fin s
        a[j] ← m 回のランク探索で得た最終点（各回の中心探索は Q₁ 反復）
    hit ← scan Small(s+1, s, Γ) over λ
        x ← Σⱼ λ[j] a[j]
        for j in Fin s
            (U, V) ← 変数ごとのランク分解を幅 d で連結
            G ← Mⱼ(x) の掃き出しから得た一般化逆行列
            C[j] ← −V G U
        D ← 変数ごとに並べた C の直和
        z ← D の中心探索（Q₂ 反復）
        w ← x + z
        inner ← scan Small(L+ℓ, n, Γ) over y
            return (Σⱼ cⱼ Det(Mⱼ(w+y)) ≠ 0)
        return inner に成功がある
    return hit に成功があれば 0、なければ 1
~~~

ここで `Small(k,N,Γ)` は $N$ 座標中の $k$ 未満の位置に格子値を書き込み、他をゼロにする探索である。`Small(0,N,Γ)` は空である。`grid` は一般体用では $1,t,\ldots,t^{g-1}$、有理数用では $0,1,\ldots,g-1$ を生成する。$J$ は一般体用のバッファ容量である。

| 部分 | 正当性・基本演算への分解 |
| --- | --- |
| 前処理 | [PITShape](../PITShape.lean) と [PITPad](../PITPad.lean) で、使用位置の判定、行列の読み出し、対角成分とゼロの書き込みを証明する。 |
| ランク探索と一般化逆行列 | [既存の反復](../../edmonds-coefficient-rank/AlgorithmCost.lean) と [掃き出し](../../edmonds-coefficient-rank/LACost.lean) に接続する。掃き出しの一回は残差の計算、位置の走査、配列の更新からなる。 |
| 数値行列式 `Det` | [PITDeterminant](../PITDeterminant.lean) と [PITDetCost](../PITDetCost.lean) で、ランク判定、逆行列の成分の走査、単位行への置換、符号付き積の更新、最後の逆数を実装する。 |
| 直和 | [PITPack](../PITPack.lean) では、項番号 $j$ と因子位置 $a$ から添字 $j+sa$ を作る。$sa$ は $s$ 回の加算で求める。 |
| 混合と応答 | [PITPrepare](../PITPrepare.lean) は和、積、[行列積](../../edmonds-coefficient-rank/ModelMatrix.lean)、[スコアを改善する探索](../../edmonds-coefficient-rank/WSCertJourney.lean) を合成する。 |
| 加重和と内外の走査 | [PITCost](../PITCost.lean) が `certSearch` を構成し、[PITPoly](../PITPoly.lean) がコスト式の多項式性を証明する。 |

## 支持探索の費用

[探索の実装](../../edmonds-coefficient-rank/WSGrid.lean) は、何もしない命令と座標・格子位置の対を列挙する。従って一段の分岐数は $Ng+1$ である。同じベクトルに至る複数の命令列もそれぞれ課金する。格子の参照元と末端処理の費用を $a,b$ とする。[証明済みの上界](../../edmonds-coefficient-rank/WSCertGrid.lean) を $W_k(a,b)$ と書くと、

$$
\begin{aligned}
U &= 5+29(N+1)+1,\\
W_0(a,b)&=1+4(N+1)+1+b+1,\\
W_{k+1}(a,b)&=(Ng+2)\bigl(W_k(2+a+1,\ a+b+U+32)+6\bigr).
\end{aligned}
$$

$U$ は一座標の上書きに使う配列生成の上界。`findCost` は支持上限 $0$ で $1$、上限 $k+1$ で $W_k(a,b+5)$ である。内外の深さは固定されるため、上書きや走査の費用を含めても多項式性が保たれる。

## 初期化、一般体、有理数

一つの固定テスト族について、テストの個数を $a$、最大引数個数を $k$、幅を $b$、必要次数と最大テスト次数の大きい方を $h$ とする。[反復上限と例外数](../../edmonds-coefficient-rank/BDWatch.lean) は

$$
Q=a(n+1)^k,\qquad E=(Q+1)\bigl(nb+h(nb+1)\bigr).
$$

二つのテスト族について $Q_1,Q_2,E_1,E_2$ を得る。[格子幅](../PITSearch.lean) は $g=E_1+E_2+sm+m+1$ である。自然数の積を反復加算で実装する [Header](../../edmonds-coefficient-rank/ModelPoly.lean) によって [Startup](../PITPlan.lean) の出力と計算量を同時に証明する。

- [一般体版](../PITField.lean) では `searchCost t m n g 0 g` を $b_0$ とし、$J=b_0+g$ とする。初期化後の時間上界は `inputCost s m n g J + b₀ * simCost J` である。`simCost` には [係数配列による分数演算と零判定](../../edmonds-coefficient-rank/SCSim.lean) が含まれる。
- [有理数版](../PITRational.lean) では `erase_rat` が入力高さや計測器を変えても同一のコードを生成することを示す。`rat_work` は高さ引数 $0$ の静的上界で時間を抑え、`rat_spec` は同じコードの出力とピークを任意の正しい高さ上界で保証する。入力が各 $H$ ビット以内でピークが $P$ のとき、[既存の補題](../../edmonds-coefficient-rank/AlgorithmRational.lean) により $2(H+P)+3$ が約分前の整数と互除法の剰余を含むビット長上界になる。

[主定理](../DetSumPIT.lean) の二つの実行節は、ともに一意な実行記録 $z$ を量化する。有理数版の入力ビット上界 $H$ は $z$ の後で全称量化される。
