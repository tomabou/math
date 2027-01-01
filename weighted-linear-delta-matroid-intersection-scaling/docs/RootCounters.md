# 圧縮根で使う整数カウンタ

`import FastLDMI.RootCounters` の `RootCounters.installed` は、`Global.Concrete.Hardware.root` と、下記のスカラー演算列を組み込んだ手続きの等式を示します。任意の入力で全体の返り値と時間を保つ置換です。実数のべき乗や対数を実行する命令は含まれません。

`RootCounters.counters` は、根探索を呼ぶ `Plate.Verified.one` と同じ内部サイズ条件 `Geometry` と `q.goal ≤ data.M^2` から、次の上限を導きます。ここで $N$ はこの呼び出しの内部サイズ、$n$ は根の軸の長さです。重みや親写像の内容には制限を加えません。

1. [Tally](../FastLDMI/Audit/RootCounters/Tally.lean) の `tally_eq` と `tally_safe` が、親ごとの件数を求める `Slate.number` の実行を照合します。零の書き込み、親の読出し、カウンタの加算と上書きを行い、$8+26n$ 操作を使います。途中のどの件数も $n$ 以下です。
2. [Qualify](../FastLDMI/Audit/RootCounters/Qualify.lean) の `qualify_eq`、`operations`、`in_range` は、ゴール $g$ と表から読んだ件数 $b$ に対し、$(4N)^7 < g^{40}$、$b^2\le Ng$、$b^2 g\le N^2$ を判定する命令を扱います。元の `Platter.times` にある `ref (x*y)` も乗算と読み書きに展開します。各行の判定に 345 操作を使い、途中の整数は $40+(4N)^{40}$ 以下です。[Labels](../FastLDMI/Audit/RootCounters/Labels.lean) の `flags_time` は、カウントから全行のフラグの書き込みまでが $15+395n$ 操作と示します。
3. [Grid](../FastLDMI/Audit/RootCounters/Grid.lean) の `grid_step` は、積の短い二軸がともに長さ $b$ のときに使う `Platter.Grid.run` の内訳です。固定係数表の精度 $r$ に対し、$b^r$ は乗算を $r$ 回反復して求めます。その値と 1 から始めるしきい値を比較し、必要な場合に限りしきい値に $N$ を掛けます。整数は $r+N^r$ 以下、係数の選択部分は $12+15r$ 操作以下です。行列積を含む全時間は、実際の選択時間と選んだプログラムの実測費用に 10 を加えた値です。
4. [Dispatch](../FastLDMI/Audit/RootCounters/Dispatch.lean) はこの選択を修復中の二つの行列積に組み込みます。`subcounts` は、各対象の列挙結果の長さと、先のカウンタで得た件数が等しいことを示します。

ここでの「操作」は算術・比較・添字・読出し・書込み・制御移動を含む単位コストモデルでの操作です。記録上の整数上限の式は証明専用です。
