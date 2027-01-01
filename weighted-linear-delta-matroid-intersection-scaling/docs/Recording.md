# 一つの命令に、一つの費用

[主定理](../FastLDMI/Main.lean) の `Recording.Detailed` は、同じ入出力と同じ実行記録について、命令と費用を一対一で照合します。証明は [Detailed.lean](../FastLDMI/Execution/Recording/Detailed.lean) にあります。

## 入力より先に固定するプログラム

[written_D25W](../FastLDMI/Statement.lean) は、同じ結論を、整数リテラルの有限な木で与えたプログラムについて述べます。`Source` は `Datum Empty` であり、体の要素を置く葉は作れません。[リテラルの読出し](../FastLDMI/Execution/Recording/Literals.lean) と[行列積係数表の復元](../FastLDMI/Execution/ReadListing.lean)を合成した [load](../FastLDMI/Execution/Recording/Load.lean) がこの木から設定を復元します。設定はただ一つに決まり、計算に使う行列積の[実装条件](Tables.md)を満たします。

[実行規則](../FastLDMI/Execution/Recording/Execute.lean) は、その設定を用いた実行に対して出力と記録列を取り出し、費用が一つずつ合っていることを要求します。入力の次元や体が変わってもプログラムの木は変わりません。木を読み込むのはコンパイル時です。個々の入力に対する寸法調整や係数の体への変換は実行時に計上します。

## 記録の内容

[Datum](../FastLDMI/Execution/Recording/Data.lean) は有限の二分木です。葉にはタグ、自然数、符号付き整数、体の要素のいずれかを置きます。枝は二つの部分木を保持します。一つの数に複数のセルを詰める処理はありません。

[Alphabet](../FastLDMI/Execution/Recording/Alphabet.lean) は、[有限の命令](Stored.md) の個々の引数から木を組み立てる写像を与えます。`lossless` が示すのは、同じ木が得られるのは元の命令が等しい場合に限るということです。証明には次が含まれます。

* [配列と集合](../FastLDMI/Execution/Recording/Arrays.lean) は、有限な添字を一巡して得た各位置の値を保持します。行列の各行についても同じです。
* [軸](../FastLDMI/Execution/Recording/Axis.lean) は長さの係数や左右の部分軸を保持します。軸と配列の組に対しても、一方だけが変わると記録が変わります。
* [保存してある木](../FastLDMI/Execution/Recording/Store.lean)、[処理履歴](../FastLDMI/Execution/Recording/Disk.lean)、[キャッシュ内の生成元](../FastLDMI/Execution/Recording/Recipe.lean) では、子の配列に対応する部分木をそれぞれ保持します。木の再帰に沿って写像の単射性を証明します。
* [制御命令](../FastLDMI/Execution/Recording/Tags.lean) には互いに異なるタグがあり、[整数演算](../FastLDMI/Execution/Recording/Digits.lean) のオペランドは別々の成分に現れます。

## 費用を変えたり、計上を落としたりするとどうなるか

[Visible](../FastLDMI/Execution/Recording/Visible.lean) の `Fee a test n x y v k` は、位置に現れる記録 `v` のもとの命令を決め、その命令に対する実装済みの手続きが課す費用が `k` であることを要求します。`Bill` は左から順に記録を一個、費用を一個ずつ照合し、両方を同時に読み切る関係です。

* [bill_unique と itemized](../FastLDMI/Execution/Recording/Bill.lean) により、実際の実行が発行した記録列に適合する費用列はちょうど一つです。適切な命令を表さない木には課金規則を与えません。
* [clocks と amount](../FastLDMI/Execution/Recording/Outcome.lean) により、実行が返す解は同じで、その時間は費用の和に一致します。複数の記録列が同じ実行を表せる場合も、費用の列は同じです。
* [cut と positive](../FastLDMI/Execution/Recording/Cut.lean) により、命令列を任意の二つの連続区間に分けると、両区間の費用列が一意に決まり、合計は元の合計に一致します。また、どれか一件でも費用を削ると和は元の実行時間より厳密に小さくなります。

## 実行中の処理との区別

記録は証明で実行を観測したものです。プログラムは観測用の木を生成、比較、展開しません。各手続きがアクセスするのは元の配列や保存した参照です。引数を木に写す作業や、証明に使う木の等式判定を単位時間で利用する箇所はありません。実際の演算と費用の導出については[コストモデル](Metering.md) と [命令ごとの手続き](Roster.md) を参照してください。
