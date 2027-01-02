# 組合せ最適化と記号行列の20本

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon の投稿者ページ](https://hexagonmath.org/users/user_e73cc5d0-fd2b-4a93-9838-c080080ac94e) · [English](README.md) · [計算量・仮定の一覧](bounds.md) · [BibTeX](matoya.bib) · [共通 LaTeX](template/README.ja.md)

20本の論文を問題別にまとめました。論文番号からは Hexagon の版履歴を、Lean の宣言名からは検証対象のコミットにある定理を開けます。

## 読む順序

- **線形マトロイド交差**　決定的な命令数を追うなら 04348、任意の共通体と実数重みなら 05444。前者はデータ移動も数え、後者は期待値と全乱数列の上限を分けます。
- **マッチング**　05948 の2回の探索を押さえ、06996 で初期化と復元の変更を追います。09194 は一般グラフで奇集合を扱い、二部グラフの手続きも一部再利用します。
- **パリティ**　対の個数を最大化するなら、行列入力は 04817、グラフの端点入力は 10384。重みがあるときは、基底の費用を最小化する 13268 と、基底を作れなくても独立な対の総重みを最大化する 00763 と NR15 を読み比べられます。
- **デルタマトロイド交差**　04675 の決定的な判定と、09200 の高確率での最適解復元を比較します。09200 の単発の失敗から実行不能は判定できません。 整数重みでの決定的な高速化は [整数重みの線形デルタマトロイド交差のスケーリング法](../weighted-linear-delta-matroid-intersection-scaling/README.ja.md) を参照してください。
- **Edmonds 問題**　09001 を入口に、係数ランクを固定上限まで拡張する 09187、重み付きの 10471、因子入力で高速化する 12918 に進めます。ランク、小行列、代入点、辞書順最小の台、指数ベクトルは別の出力です。
- **行列式の恒等性判定**　09187 で一つの行列式が恒等的にゼロかを判定し、[13433](https://hexagonmath.org/2612.13433) で複数の行列式が互いに打ち消し合う場合に進みます。

## 線形マトロイド交差

### [2612.04348](https://hexagonmath.org/2612.04348) · 固定有限体での重み付き線形マトロイド交差

行フルランクで $1\le r\le N$、整数重みの絶対値は $(N+2)^d$ 以下。データ移動や再試行を含む決定的な Word RAM 命令数を評価。

[PDF](../weighted-linear-matroid-intersection/paper/main.pdf) · [TeX](../weighted-linear-matroid-intersection/paper/main.tex) · [保証範囲と履歴](../weighted-linear-matroid-intersection/paper/RECORD.md) · [`WMI.deterministic_word_ram`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-matroid-intersection/WMI/DeterministicWordRAM.lean#L18)

### [2612.05444](https://hexagonmath.org/2612.05444) · 任意の体での重み付き線形マトロイド交差

実数重みを許し、全乱数列で正解。正の次元で期待演算数は対数因子を除き $nr^{3/2}$、上限は $O(nr^3)$。

[PDF](../weighted-linear-matroid-intersection-nr32/paper/main.pdf) · [TeX](../weighted-linear-matroid-intersection-nr32/paper/main.tex) · [保証範囲と履歴](../weighted-linear-matroid-intersection-nr32/paper/RECORD.md) · [`WLMI.uniform_rational`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-matroid-intersection-nr32/WLMI.lean#L120)

## 重み付きマッチング

### [2612.05948](https://hexagonmath.org/2612.05948) · 二部グラフの重み付きマッチング

実数重み。決定的に最小費用完全マッチングの有無と最大重みマッチングを扱う。

[PDF](../weighted-bipartite-matching/paper/main.pdf) · [TeX](../weighted-bipartite-matching/paper/main.tex) · [保証範囲と履歴](../weighted-bipartite-matching/paper/RECORD.md) · [`WM.weighted_bipartite_matching_full`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-bipartite-matching/BitBound/Main.lean#L42)

### [2612.06996](https://hexagonmath.org/2612.06996) · 二値の費用を使う二部マッチング

固定した正の ε ごとにプログラムを選ぶ。保証は漸近的で、小さな内部問題には基本手法を使う。

[PDF](../weighted-bipartite-matching-near-linear/paper/main.pdf) · [TeX](../weighted-bipartite-matching-near-linear/paper/main.tex) · [保証範囲と履歴](../weighted-bipartite-matching-near-linear/paper/RECORD.md) · [`WM.weighted_bipartite_matching_strong`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-bipartite-matching-near-linear/BinaryNear/Main.lean#L312)

### [2612.09194](https://hexagonmath.org/2612.09194) · 一般グラフの重み付きマッチング

実数重み。全乱数列で正答する Las Vegas 法。期待演算数、全実行の上界、有理数の記録長を区別。

[PDF](../weighted-matching/paper/main.pdf) · [TeX](../weighted-matching/paper/main.tex) · [保証範囲と履歴](../weighted-matching/paper/RECORD.md) · [`GM.main`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-matching/GeneralMatching/Main.lean#L37)

### [2701.00570](https://hexagonmath.org/2701.00570) · [Pfaffian 向きを多項式時間で求める](../pfaffian-recognition/README.ja.md)

すべての完全マッチングの符号が一致するように辺を向き付けられるでしょうか。完全マッチングが指数個あっても、辺数を $m$ とすると、二元体上で必要な方程式は高々 $m+2$ 本です。符号の不一致を多項式の恒等性判定で検出し、決定的多項式時間で向きを構成するか、存在しないと判定します。

[English PDF](../pfaffian-recognition/paper/main.pdf) · [TeX](../pfaffian-recognition/paper/main.tex) · [日本語 PDF](../pfaffian-recognition/paper/main-ja.pdf) · [日本語 TeX](../pfaffian-recognition/paper/main-ja.tex) · [論文情報](../pfaffian-recognition/paper/RECORD.md) · [`Pfaffian.pfaffian_recognition_in_p`](https://github.com/tomabou/math/blob/8b56052b7c97f34f34882b74042a18db7626b1a9/pfaffian-recognition/PfaffianRecognition/Main.lean#L120)

## 有向グラフ

### [2701.01213](https://hexagonmath.org/2701.01213) · [偶数長の最短単純有向閉路を求める決定性多項式時間アルゴリズム](../shortest-even-directed-cycle/README.ja.md)

逆向きの辺が対になっていれば長さ2の閉路ができます。一方、三角形を2周すると頂点が重複するため、単純閉路にはなりません。ブール隣接行列から、偶数長の単純有向閉路のうち最短のものを辺集合として返します。存在しない場合は全成分が偽の行列を返します。

[日本語版](../shortest-even-directed-cycle/paper/main-ja.pdf) · [図解](../shortest-even-directed-cycle/paper/guide-ja.pdf) · [SEDC.shortest_even_directed_cycle](https://github.com/tomabou/math/blob/fcd490c358f38d28a2af28a7f5563c3da3c639f1/shortest-even-directed-cycle/SEDC.lean#L25) · [検証手順](../shortest-even-directed-cycle/docs/Verification.md)

## マトロイドパリティ

### [2612.04817](https://hexagonmath.org/2612.04817) · 任意の体での線形マトロイドパリティ

正の行フルランクで列が対になった行列。一般の体と、対をまとめられる固定有限体での計算量を分離。

[PDF](../linear-matroid-parity/paper/paper.pdf) · [TeX](../linear-matroid-parity/paper/paper.tex) · [保証範囲と履歴](../linear-matroid-parity/paper/RECORD.md) · [`UMP.any_field_core`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/linear-matroid-parity/UMP/UnitDeterministic.lean#L118)

### [2612.10384](https://hexagonmath.org/2612.10384) · グラフィックマトロイドパリティ

辺の端点から直接、和が森となる辺対を最大個数求める。密度ごとの適用範囲を明記。

[PDF](../graphic-matroid-parity/paper/paper.pdf) · [TeX](../graphic-matroid-parity/paper/paper.tex) · [保証範囲と履歴](../graphic-matroid-parity/paper/RECORD.md) · [`GMP.main`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/graphic-matroid-parity/GMP.lean#L70)

### [2612.13268](https://hexagonmath.org/2612.13268) · 重み付き線形マトロイドパリティ

対を丸ごと選んだ基底の総費用を最小化。正の行数での算術 RAM と、固定有限体かつ多項式有界な整数重みでのワード RAM の保証を区別。

[PDF](../weighted-linear-matroid-parity/paper/main.pdf) · [TeX](../weighted-linear-matroid-parity/paper/main.tex) · [保証範囲と履歴](../weighted-linear-matroid-parity/paper/RECORD.md) · [`WeightedLinearMatroidParity.timeBound`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-linear-matroid-parity/Lean/PortEpochWeightedParityMain.lean#L9)

### [2701.00763](https://hexagonmath.org/2701.00763) · 符号付き整数重みの線形マトロイドパリティ

[4 行 3 対の例](../weighted-linear-matroid-parity-nr53/README.ja.md#原稿の-4-行-3-対の例)では、重み 5 の対を取ると、残りのどちらの対を加えても同じ列が重複します。軽い二対を選べば 4 列が一次独立になり、合計は $3+3=6$ です。NR53 はこのように、選んだ列がすべて一次独立になる範囲で総重みを最大化します。符号付き整数重みを一桁ずつ処理することで、行数と重みの上限が固定なら、計算量は対数因子を除いて列数に比例します。

[日本語 PDF](../weighted-linear-matroid-parity-nr53/paper/main-ja.pdf) · [日本語 TeX](../weighted-linear-matroid-parity-nr53/paper/main-ja.tex) · [English PDF](../weighted-linear-matroid-parity-nr53/paper/main.pdf) · [English TeX](../weighted-linear-matroid-parity-nr53/paper/main.tex) · [論文と Lean の対応](../weighted-linear-matroid-parity-nr53/paper/README.md) · [`NR53.weighted_linear_matroid_parity`](https://github.com/tomabou/math/blob/cb518560cf3931b19baabdc307563e84492b56a8/weighted-linear-matroid-parity-nr53/NR53/Main.lean#L32)

### [NR15](../weighted-linear-matroid-parity-nr15/README.ja.md) · 重み付き線形マトロイドパリティの行数指数の改善

[00763](https://hexagonmath.org/2701.00763) と同じ問題で、行数の指数を $5/3+\varepsilon$ から $3/2+\varepsilon$ に下げます。[デルタマトロイド交差のスケーリング法](https://hexagonmath.org/2701.00775)で着想した再帰を使い、各桁で小さい重み付き問題に前段のアルゴリズムを適用します。再帰呼出しで処理するのは一桁です。入力の重みの全桁をたどるのは外側のループだけなので、$\log(2+W)$ の因子は一つです。

[日本語 PDF](../weighted-linear-matroid-parity-nr15/paper/main-ja.pdf) · [日本語 TeX](../weighted-linear-matroid-parity-nr15/paper/main-ja.tex) · [English PDF](../weighted-linear-matroid-parity-nr15/paper/main.pdf) · [English TeX](../weighted-linear-matroid-parity-nr15/paper/main.tex) · [論文と Lean の対応](../weighted-linear-matroid-parity-nr15/paper/README.md) · [`NR15.weighted_linear_matroid_parity_elementary`](../weighted-linear-matroid-parity-nr15/Elementary15.lean#L21)

## デルタマトロイド交差

### [2612.04675](https://hexagonmath.org/2612.04675) · 決定的な重み付き線形デルタマトロイド交差

共通体上の交代行列と順序体の重み。両側の証人を返すか、実行不能を判定。演算数 $O(N^5)$、記憶量 $O(N^3)$ 語。

[PDF](../weighted-linear-delta-matroid-intersection/paper/paper.pdf) · [TeX](../weighted-linear-delta-matroid-intersection/paper/paper.tex) · [保証範囲と履歴](../weighted-linear-delta-matroid-intersection/paper/RECORD.md) · [`LDMI.weighted_ldmi`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-delta-matroid-intersection/LDMI/Main.lean#L22)

### [2612.09200](https://hexagonmath.org/2612.09200) · 線形デルタマトロイド交差の証人復元

符号付き整数重み。解があるとき高確率で最適解を得る。単発の失敗は実行不能の証明にならない。

[PDF](../deltamatroid-intersection/paper/main.pdf) · [TeX](../deltamatroid-intersection/paper/main.tex) · [保証範囲と履歴](../deltamatroid-intersection/paper/RECORD.md) · [`Delta.weighted_delta_intersection`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/deltamatroid-intersection/Delta/Main.lean#L50)

### [2701.00775](https://hexagonmath.org/2701.00775) · 整数重みの線形デルタマトロイド交差のスケーリング法

[04675](https://hexagonmath.org/2612.04675) は順序体上の重みに対して $O(N^5)$ 演算を保証します。重みが絶対値 $W$ 以下の整数なら、一桁ずつ処理することで、固定した $\varepsilon>0$ ごとに $O_\varepsilon(N^{5/2+\varepsilon}\log(2+W))$ 演算で最適解と両側の証人を求めるか、実行不能と判定できます。

[PDF](../weighted-linear-delta-matroid-intersection-scaling/paper/main.pdf) · [TeX](../weighted-linear-delta-matroid-intersection-scaling/paper/main.tex) · [原稿案内](../weighted-linear-delta-matroid-intersection-scaling/paper/README.md) · [`FastLDMI.weighted_linear_delta_matroid_intersection`](https://github.com/tomabou/math/blob/54320a0b7a34901d3be7f646c8bdbd3a126a2b12/weighted-linear-delta-matroid-intersection-scaling/FastLDMI/Main.lean#L54)

## Edmonds 問題

### [2612.09001](https://hexagonmath.org/2612.09001) · 係数ランクが 2 以下の Edmonds 問題

密な係数行列からランク、小行列、代入点を求める。評価点集合の有無と有理数の場合で命令数が変わる。

[PDF](../edmonds-2r/paper/main.pdf) · [TeX](../edmonds-2r/paper/main.tex) · [保証範囲と履歴](../edmonds-2r/paper/RECORD.md) · [`SymbolicRank.edmonds_rank_two`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/edmonds-2r/lean/Edmonds.lean#L75)

### [2612.09187](https://hexagonmath.org/2612.09187) · 係数ランク上限を固定した Edmonds 問題

固定した $d$ ごとに多項式時間で可換ランクを計算。テストの族と多項式は $d$ に依存し得る。

[PDF](../edmonds-coefficient-rank/paper/main.pdf) · [TeX](../edmonds-coefficient-rank/paper/main.tex) · [保証範囲と履歴](../edmonds-coefficient-rank/paper/RECORD.md) · [`BoundedRank.fixed_coefficient_rank`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/edmonds-coefficient-rank/Main.lean#L59)

### [2612.10471](https://hexagonmath.org/2612.10471) · 重み付き Edmonds 問題

各変数の係数ランク上限を固定し、変数に符号付き整数重みを与える。正方行列の行列式に現れる非零単項式の最大重みを計算し、零多項式の場合は別のフラグを返す。

[PDF](../weighted-edmonds/paper/main.pdf) · [TeX](../weighted-edmonds/paper/main.tex) · [保証範囲と履歴](../weighted-edmonds/paper/RECORD.md) · [`WeightedEdmonds.strong_degree`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-edmonds/WeightedEdmonds.lean#L20)

### [2612.12918](https://hexagonmath.org/2612.12918) · 因子入力による Edmonds 問題の高速化

各変数の係数ランクは2以下。ランク計算は因子入力かつ $0<\varepsilon<0.005$ のとき三次未満。密な入力の走査・因子分解には三次かかり得る。

[PDF](../rank2-edmonds/paper/main.pdf) · [TeX](../rank2-edmonds/paper/main.tex) · [保証範囲と履歴](../rank2-edmonds/paper/RECORD.md) · [`Rank2.compiled`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/rank2-edmonds/Rank2/Compiled.lean#L24)

## 多項式の恒等性判定

### [2612.13433](https://hexagonmath.org/2612.13433) · 係数ランクが有界な行列式の和の恒等性判定

二つの行列式の差が $-x_1x_2x_3$ なら、原点からどの一変数を動かしても差はゼロのままです。図1では、評価の中心を移すと一変数の変更だけで差を検出できる様子を示します。[09187](https://hexagonmath.org/2612.09187) の共通中心の定理を使い、行列式の個数と各変数の係数行列のランク上限を固定すると、任意の体上で重み付き和が零多項式かどうかを決定的多項式時間で判定できます。

[日本語 PDF](../determinant-sum-pit/paper/main-ja.pdf) · [日本語 TeX](../determinant-sum-pit/paper/main-ja.tex) · [English PDF](../determinant-sum-pit/paper/main.pdf) · [English TeX](../determinant-sum-pit/paper/main.tex) · [保証範囲と履歴](../determinant-sum-pit/paper/RECORD.md) · [`BoundedRank.fixed_sum_pit`](https://github.com/tomabou/math/blob/03a08dc173b9beb14ae26e0dd7b71c84de6d29e5/determinant-sum-pit/DetSumPIT.lean#L48)
