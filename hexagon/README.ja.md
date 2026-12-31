# 組合せ最適化と記号行列の14本

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon の投稿者ページ](https://hexagonmath.org/users/user_e73cc5d0-fd2b-4a93-9838-c080080ac94e) · [English](README.md) · [計算量・仮定の一覧](bounds.md) · [BibTeX](matoya.bib) · [共通 LaTeX](template/README.ja.md)

2026年12月31日時点で Hexagon に掲載された14本を、問題別に読み比べるための案内です。論文番号は Hexagon の各版に共通のページに、PDF はリポジトリの英語原稿に、Lean の宣言名は特定のコミットでの定義箇所に移動します。投稿後の版の確認には Hexagon の履歴を使ってください。

## 読む順序

- **線形マトロイド交差**　決定的な命令数を追うなら 04348、任意の共通体と実数重みなら 05444。前者はデータ移動も数え、後者は期待値と全乱数列の上限を分けます。
- **マッチング**　05948 の2回の探索を押さえ、06996 で初期化と復元の変更を追います。09194 は一般グラフで奇集合を扱い、二部グラフの手続きも一部再利用します。
- **パリティ**　列の対を与える 04817 と、端点から森を扱う 10384 を比べます。13268 では対を丸ごと選び、基底の費用を最小化します。10384 は図 1、アルゴリズム 1、第 15 節、第 16 節の順で概要を追えます。
- **デルタマトロイド交差**　04675 の決定的な判定と、09200 の高確率での最適解復元を比較します。09200 の単発の失敗から実行不能は判定できません。
- **Edmonds 問題**　09001 を入口に、係数ランクを固定上限まで拡張する 09187、重み付きの 10471、因子入力で高速化する 12918 に進めます。ランク、小行列、代入点、辞書順最小の台、指数ベクトルは別の出力です。

## 線形マトロイド交差

### [2612.04348](https://hexagonmath.org/2612.04348) · 固定有限体での重み付き線形マトロイド交差

行フルランクで $1\le r\le N$、整数重みの絶対値は $(N+2)^d$ 以下。データ移動や再試行を含む決定的な Word RAM 命令数を評価。

[PDF](https://github.com/tomabou/weighted-linear-matroid-intersection/blob/main/paper/main.pdf) · [TeX](https://github.com/tomabou/weighted-linear-matroid-intersection/blob/main/paper/main.tex) · [保証範囲と履歴](https://github.com/tomabou/weighted-linear-matroid-intersection/blob/main/paper/RECORD.md) · [`WMI.deterministic_word_ram`](https://github.com/tomabou/weighted-linear-matroid-intersection/blob/8cd450e01a02f2328b3f5060ef1c69c02cdb700a/WMI/DeterministicWordRAM.lean#L18)

### [2612.05444](https://hexagonmath.org/2612.05444) · 任意の体での重み付き線形マトロイド交差

実数重みを許し、全乱数列で正解。正の次元で期待演算数は対数因子を除き $nr^{3/2}$、上限は $O(nr^3)$。

[PDF](https://github.com/tomabou/WMI_strong_nr32/blob/main/paper/main.pdf) · [TeX](https://github.com/tomabou/WMI_strong_nr32/blob/main/paper/main.tex) · [保証範囲と履歴](https://github.com/tomabou/WMI_strong_nr32/blob/main/paper/RECORD.md) · [`WLMI.uniform_rational`](https://github.com/tomabou/WMI_strong_nr32/blob/d7cf401f7be6f7259050771471047ce02cb5deed/WLMI.lean#L120)

## 重み付きマッチング

### [2612.05948](https://hexagonmath.org/2612.05948) · 二部グラフの重み付きマッチング

実数重み。決定的に最小費用完全マッチングの有無と最大重みマッチングを扱う。

[PDF](https://github.com/tomabou/bi_matching_strong/blob/main/paper/main.pdf) · [TeX](https://github.com/tomabou/bi_matching_strong/blob/main/paper/main.tex) · [保証範囲と履歴](https://github.com/tomabou/bi_matching_strong/blob/main/paper/RECORD.md) · [`WM.weighted_bipartite_matching_full`](https://github.com/tomabou/bi_matching_strong/blob/d7a60450574ab857397865a1bceada6787fdeb0a/BitBound/Main.lean#L42)

### [2612.06996](https://hexagonmath.org/2612.06996) · 二値の費用を使う二部マッチング

固定した正の ε ごとにプログラムを選ぶ。保証は漸近的で、小さな内部問題には基本手法を使う。

[PDF](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/main/paper/main.pdf) · [TeX](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/main/paper/main.tex) · [保証範囲と履歴](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/main/paper/RECORD.md) · [`WM.weighted_bipartite_matching_strong`](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/BinaryNear/Main.lean#L312)

### [2612.09194](https://hexagonmath.org/2612.09194) · 一般グラフの重み付きマッチング

実数重み。全乱数列で正答する Las Vegas 法。期待演算数、全実行の上界、有理数の記録長を区別。

[PDF](https://github.com/tomabou/weighted-matching/blob/main/paper/main.pdf) · [TeX](https://github.com/tomabou/weighted-matching/blob/main/paper/main.tex) · [保証範囲と履歴](https://github.com/tomabou/weighted-matching/blob/main/paper/RECORD.md) · [`GM.main`](https://github.com/tomabou/weighted-matching/blob/6953bc2c1e196ed761f5c06e2924056fe3f61ad1/GeneralMatching/Main.lean#L37)

## マトロイドパリティ

### [2612.04817](https://hexagonmath.org/2612.04817) · 任意の体での線形マトロイドパリティ

正の行フルランクで列が対になった行列。一般の体と、対をまとめられる固定有限体での計算量を分離。

[PDF](https://github.com/tomabou/linear_matroid_parity_nr32/blob/main/paper/paper.pdf) · [TeX](https://github.com/tomabou/linear_matroid_parity_nr32/blob/main/paper/paper.tex) · [保証範囲と履歴](https://github.com/tomabou/linear_matroid_parity_nr32/blob/main/paper/RECORD.md) · [`UMP.any_field_core`](https://github.com/tomabou/linear_matroid_parity_nr32/blob/e239aabf281d5200566e0c545d35a6824c868acb/UMP/UnitDeterministic.lean#L118)

### [2612.10384](https://hexagonmath.org/2612.10384) · グラフィックマトロイドパリティ

辺の端点から直接、和が森となる辺対を最大個数求める。密度ごとの適用範囲を明記。

[PDF](../graphic-matroid-parity/paper/paper.pdf) · [TeX](../graphic-matroid-parity/paper/paper.tex) · [保証範囲と履歴](../graphic-matroid-parity/paper/RECORD.md) · [`GMP.main`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/graphic-matroid-parity/GMP.lean#L70)

### [2612.13268](https://hexagonmath.org/2612.13268) · 重み付き線形マトロイドパリティ

対を丸ごと選んだ基底の総費用を最小化。正の行数での算術 RAM と、固定有限体かつ多項式有界な整数重みでのワード RAM の保証を区別。

[PDF](../weighted-linear-matroid-parity/paper/main.pdf) · [TeX](../weighted-linear-matroid-parity/paper/main.tex) · [保証範囲と履歴](../weighted-linear-matroid-parity/paper/RECORD.md) · [`WeightedLinearMatroidParity.timeBound`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-linear-matroid-parity/Lean/PortEpochWeightedParityMain.lean#L9)

## デルタマトロイド交差

### [2612.04675](https://hexagonmath.org/2612.04675) · 決定的な重み付き線形デルタマトロイド交差

共通体上の交代行列と順序体の重み。両側の証人を返すか、実行不能を判定。演算数 $O(N^5)$、記憶量 $O(N^3)$ 語。

[PDF](https://github.com/tomabou/WeightedLDMI/blob/main/paper/paper.pdf) · [TeX](https://github.com/tomabou/WeightedLDMI/blob/main/paper/paper.tex) · [保証範囲と履歴](https://github.com/tomabou/WeightedLDMI/blob/main/paper/RECORD.md) · [`LDMI.weighted_ldmi`](https://github.com/tomabou/WeightedLDMI/blob/4bf4af0f4c5ce31640b2c1701b77401517dd2573/LDMI/Main.lean#L22)

### [2612.09200](https://hexagonmath.org/2612.09200) · 線形デルタマトロイド交差の証人復元

符号付き整数重み。解があるとき高確率で最適解を得る。単発の失敗は実行不能の証明にならない。

[PDF](https://github.com/tomabou/deltamatroid-intersection/blob/main/paper/main.pdf) · [TeX](https://github.com/tomabou/deltamatroid-intersection/blob/main/paper/main.tex) · [保証範囲と履歴](https://github.com/tomabou/deltamatroid-intersection/blob/main/paper/RECORD.md) · [`Delta.weighted_delta_intersection`](https://github.com/tomabou/deltamatroid-intersection/blob/9b5e57bc60f285f3674bad76a0fd12a35676eee5/Delta/Main.lean#L50)

## Edmonds 問題

### [2612.09001](https://hexagonmath.org/2612.09001) · 係数ランクが 2 以下の Edmonds 問題

密な係数行列からランク、小行列、代入点を求める。評価点集合の有無と有理数の場合で命令数が変わる。

[PDF](https://github.com/tomabou/edmonds-2r/blob/main/paper/main.pdf) · [TeX](https://github.com/tomabou/edmonds-2r/blob/main/paper/main.tex) · [保証範囲と履歴](https://github.com/tomabou/edmonds-2r/blob/main/paper/RECORD.md) · [`SymbolicRank.edmonds_rank_two`](https://github.com/tomabou/edmonds-2r/blob/4627b6452ae9a4ae4dc472280da5f849c7d0e064/lean/Edmonds.lean#L75)

### [2612.09187](https://hexagonmath.org/2612.09187) · 係数ランク上限を固定した Edmonds 問題

固定した $d$ ごとに多項式時間で可換ランクを計算。テストの族と多項式は $d$ に依存し得る。

[PDF](../edmonds-coefficient-rank/paper/main.pdf) · [TeX](../edmonds-coefficient-rank/paper/main.tex) · [保証範囲と履歴](../edmonds-coefficient-rank/paper/RECORD.md) · [`BoundedRank.fixed_coefficient_rank`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/edmonds-coefficient-rank/Main.lean#L59)

### [2612.10471](https://hexagonmath.org/2612.10471) · 重み付き Edmonds 問題

各変数の係数ランク上限を固定し、変数に符号付き整数重みを与える。正方行列の行列式に現れる非零単項式の最大重みを計算し、零多項式の場合は別のフラグを返す。

[PDF](../weighted-edmonds/paper/main.pdf) · [TeX](../weighted-edmonds/paper/main.tex) · [保証範囲と履歴](../weighted-edmonds/paper/RECORD.md) · [`WeightedEdmonds.strong_degree`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-edmonds/WeightedEdmonds.lean#L20)

### [2612.12918](https://hexagonmath.org/2612.12918) · 因子入力による Edmonds 問題の高速化

各変数の係数ランクは2以下。ランク計算は因子入力かつ $0<\varepsilon<0.005$ のとき三次未満。密な入力の走査・因子分解には三次かかり得る。

[PDF](../rank2-edmonds/paper/main.pdf) · [TeX](../rank2-edmonds/paper/main.tex) · [保証範囲と履歴](../rank2-edmonds/paper/RECORD.md) · [`Rank2.compiled`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/rank2-edmonds/Rank2/Compiled.lean#L24)
