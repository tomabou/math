# 一般グラフの重み付きマッチングに対する強多項式時間ラスベガス型アルゴリズム

**Kazuki Matoya** · [日本語論文](paper/main-ja.pdf) · [English paper](paper/main.pdf) · [English README](README.md) · [論文と Lean の対応表](docs/proof-map.md)

[Hexagon 2612.09194](https://hexagonmath.org/2612.09194) · [英語 TeX](paper/main.tex) · [日本語 TeX](paper/main-ja.tex) · [保証範囲と改訂履歴](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [13本の比較](https://github.com/tomabou/math/blob/main/hexagon/README.ja.md)

任意の実数重みをもつ無向グラフに対し、一つのラスベガス型アルゴリズムで最大重みマッチングと最小費用完全マッチングを求めます。完全マッチングが存在しない場合は、そのことも判定します。Lean 4 で正当性と停止性に加え、**強多項式性**を証明しました。重みの大きさや精度に依存しない操作数の上界と、有理入力に対する中間値のビット長の多項式上界が、同じプログラムの実行について成り立ちます。

[主定理 `GM.main`](GeneralMatching/Main.lean) は、任意の実数 $\varepsilon>0$ に対して、[プログラム](GeneralMatching/Program.lean)のパラメータ `p`、`H` と正定数 `C`、`K` を、入力や乱数列を受け取る前に固定します。

```lean
theorem main {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : WM.Near.Plan) (H : ℕ) (C : ℝ) (K : ℕ),
      0 < C ∧ 0 < K ∧ StronglyPolynomial ε C K (program p H)
```

[`GM.StronglyPolynomial`](GeneralMatching/Main.lean) の五つの項目は、[実行の仕様 `GM.Guarantee`](GeneralMatching/Fresh/Guarantee.lean)、辺数だけを使う操作数の上界、算術記録、中間値のビット長、出力の符号長です。[定義の表示結果](Statement.txt)で各項目を確認できます。[パラメータの選択](GeneralMatching/Core/Link.lean)では、輸送の手順を定める `p` と表の深さの下限 `H` を決めます。探索や輸送を解く別のアルゴリズムの存在を主定理の仮定に置いていません。

## 入力と結論

[問題の定義](GeneralMatching/Problem.lean) では、頂点を 0 から n−1 までの番号で表します。入力は頂点数と、辺番号・両端点・実数重みを記録した辺のリストです。辺番号は互いに異なる自然数です。辺番号にはリスト中の位置を使えます。空グラフ、孤立点、ループ、平行辺、同じ重みの辺、負の重みを許します。マッチングでは選んだ辺の全端点を合わせたリストに重複がないため、ループは選べません。

| 同じプログラムの実行に対する結論 | 内容 |
|---|---|
| 最小費用完全マッチング | 出力の第 1 成分が `none` となることと完全マッチングが存在しないことが同値です。`some M` なら M は最小費用完全マッチングです。 |
| 最大重みマッチング | 第 2 成分は空のマッチングも含めた全マッチングの中で重みの総和を最大にします。 |
| 停止と正当性 | 初期作業領域の内容と二つのビット列がどのようなものでも停止し、両方の結論を満たします。 |
| 全経路の操作数 | $T \le C(1+m n^{1+\varepsilon})$ |
| 独立で公平なビットに対する期待操作数 | $\mathbb{E}[T] \le C(1+m n^{1/2+\varepsilon})$ |
| 辺数だけで表した全経路の上界 | $T^{10} \le K(m+1)^{21}$ |

ここで $n$ は頂点数、$m$ はループや平行辺を含む入力辺の本数、$T$ は一回の実行の基本操作数です。[時間上界の定義](GeneralMatching/Growth.lean) は空入力のための定数項を含みます。二つの解を得るための前処理、二回の最適化、一ビットごとの乱数の読み出し、結果の復元は全て $T$ に含まれます。

**証明の要点**　奇集合の森と、タイトな辺の一部を記録するグラフを保ちます。記録グラフの最大本数マッチングを並べた列を考えます。同じマッチングを何度選んでも構いません。各根の印の数は、その根を未被覆にできる回数の下限です。全ての根に対する条件を同じ列で満たせるように印を選びます。価格の更新で未被覆数が変わらない場合にも、印の増加によって進捗を測れます。更新後の記録グラフが構造の検査に通らない場合は、その更新を破棄し、直前の正しい状態から決定的な増加路探索で仕上げます。

## 強多項式性と有理入力

**操作数の十乗を評価する理由**　孤立点が多いと、頂点数 $n$ の値はその二進表記の長さに比べて非常に大きくなり得ます。[入力の帰着](GeneralMatching/Reduction.lean)を行うと、それぞれの正規化後のグラフで辺数 $M$ と頂点数 $N$ が $M\le 4m$、$N\le 2M$ を満たします。そこで [`GM.Bits.tune`](GeneralMatching/Bits/Timing.lean) は $\min(\varepsilon,1/10)$ に合わせてパラメータを選びます。同じプログラムのまま、元の二つの操作数上界に加えて、全経路で $T=O_\varepsilon((m+1)^{21/10})$ が得られます。十乗して指数の分母を払った不等式を、ビット長の証明で使います。

有理入力の長さ $B$ は [`inputBits`](GeneralMatching/Bits/Length/Input.lean) で定義します。頂点数の二進桁数を一度だけ数え、各辺について辺番号と両端点の番号の二進桁数、重みの符号一ビット、既約分数の分子の絶対値と正の分母の二進桁数を加えます。零の桁数は一です。プログラムには、有理重みをそのまま厳密に実数に埋め込んだ入力を与えます。

| 一回の実行について測る量 | 上界 | Lean での証明 |
|---|---|---|
| 算術記録に現れる数の個数 | $3T$ | [`trace`](GeneralMatching/Main.lean) |
| 一項当たりのビット長（符号と既約分数の分子・分母） | $K(B+1)^{19}$ | [`measure` と `powers`](GeneralMatching/Bits/Length/Measure.lean) |
| 同じ値の出現を毎回数えた算術記録の総ビット長 | $K(B+1)^{21}$ | [`length_bound`](GeneralMatching/Bits/Length/Trace.lean) |
| 二つの出力を有理数で表したときの合計符号長 | $4B$ | [`answer_bound`](GeneralMatching/Bits/Length.lean) |

[算術記録 `Cmd.trace`](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/BitBound/Trace.lean#L15-L87) は実際に通った分岐に沿って、数値定数、自然数と重みの算術演算の入力と結果、比較の両辺、配列の添字、反復のカウンタを順に記録します。ビット長を測るための列で、プログラムはこの列を保存しません。入力と二つの乱数列の所定の接頭辞を固定すると、[記録の内容と順序](GeneralMatching/Bits/Invariance.lean)は初期作業領域に依存しません。[算術の安全性の証明](GeneralMatching/Bits/Certificate.lean)は一般グラフ用プログラムの構文そのものを検査します。有理入力では、どの初期作業領域に対しても、[一つの有理数列を実数に埋め込むと算術記録に一致すること](GeneralMatching/Bits/Length/Trace.lean)まで示します。

**ビット長とビット演算時間は別の量です。** 操作数 $T$ の評価では、厳密な算術や比較を単位コストで数えます。各演算をビット単位で行う場合の所要時間、浮動小数点の丸め誤差、実機での実行時間は評価の対象外です。

## 再検証する

[elan](https://lean-lang.org/install/) と Git を準備し、プロジェクトのルートで次の二行を Bash で実行します。Lean 4.24.0 を使い、[Lake のマニフェスト](lake-manifest.json)に依存版を固定しています。初回にはネットワーク接続が必要です。

```bash
bash scripts/cache.sh
bash scripts/verify.sh
```

一行目は [MathlibImports.txt](MathlibImports.txt) に挙げたモジュールとその依存先のキャッシュを取得します。二行目は [検証スクリプト](scripts/verify.sh)で、`lake build GeneralMatching` の後、次の四つの検査を実行します。

| 個別に実行するコマンド | 同梱の出力 |
|---|---|
| `lake env lean -DwarningAsError=true Statement.lean` | [主定理と仕様](Statement.txt) |
| `lake env lean -DwarningAsError=true Audit.lean` | [依存公理](Axioms.txt) |
| `lake env lean -DwarningAsError=true examples/OneRun.lean` | [主定理の使用例](examples/OneRun.lean) |
| `lake env lean -DwarningAsError=true --run Replay.lean` | [カーネルでの再検証](Kernel.txt) |

[Audit.lean](Audit.lean) は 104 件の `#print axioms` で主定理と各部の依存公理を表示します。[出力記録](Axioms.txt) の主定理の欄は `[propext, Classical.choice, Quot.sound]` です。[Replay.lean](Replay.lean) では、一般マッチングと読み込んだ二部マッチング関連モジュールを基礎環境から外し、各モジュールの論理宣言を依存順に Lean のカーネルに再投入します。`unsafe` または `partial` と記されたコンパイラ用の内部宣言は対象外です。新しい公理や上の三公理以外への依存を検出すると失敗します。[同梱の検証記録](Kernel.txt)では、本体 **351 モジュール**と依存先のマッチング関連 **700 モジュール**から計 **27,694 宣言**を再検証しています。

[`Consumer.one_run`](examples/OneRun.lean) は `GM.main` を利用する例です。主定理の公開仕様から、任意に固定した初期作業領域での期待上界と、有理数入力の各実行についての最適性、操作数、記録と出力の長さを一つの命題として導きます。同じファイルの `TraceExample.illustration` は論文第 9.1 節の数値例も検査します。添字を計算して配列を読む一回の実行で、13 操作、記録は 7 項で合計 40 ビットです。どちらの例も本体のカーネル再検証とは別に検査します。

主定理だけを読み込んで型や定義を調べるには次のコードを使えます。

```lean
import GeneralMatching.Main
#check GM.main
#print GM.StronglyPolynomial
#print GM.program
#print GM.Guarantee
#print GM.Correct
#print GM.rate
#print GM.Bits.LengthBound
#print GM.Bits.outputBits
#print axioms GM.main
```

## 計算モデル

Kazuki Matoya 氏の[二部マッチングのプレプリント](https://hexagonmath.org/2612.06996v1)に付随する [weighted_bipartite_matching_near_linear](https://github.com/tomabou/weighted_bipartite_matching_near_linear/tree/1c6e41980bf1ffa188b5c19cb06f74e883855f9b) のコミット `1c6e41980bf1ffa188b5c19cb06f74e883855f9b` を固定し、二部マッチング側の動的計算や費用の証明を利用します。同リポジトリの [Code](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/WeightedMatching/Code.lean) と [Cmd](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/WeightedMatching/RAM/Code.lean) がコスト付き疑似コードと実行意味論です。

- スカラー演算、比較、参照の射影、リストや二分木の 1 セルの操作を基本とします。除算には零判定の費用も入ります。配列は単一要素を読み書きします。組には参照を格納します。自然数の添字演算を単位コストとし、入力辺の番号も配列の添字に使用します。
- `Cmd.run` と `Code.run` が構文木をたどり、結果 `val` と基本操作数 `time` を一緒に返します。任意の Lean 関数を基本操作にしたり、費用を引数として指定したりする命令はありません。各プログラムの型が指定する数学的関数との一致は `Cmd.value` と `Code.value` で保証されます。
- 反復は有限列走査と回数上限付きループです。探索が上限到達より先に成功することを [Driver.search_spec](GeneralMatching/Driver/Loop.lean) が示します。証明用の有限集合、極値、存在証人は実行時に読み出しません。
- [増加路探索の進捗量](GeneralMatching/Driver/Rank.lean) や [試行の予算](GeneralMatching/ScheduleBound.lean) は上界の証明にのみ使います。`GM.Guarantee` は直接 `p.run` の `time` を評価します。`noncomputable` は厳密な実数などを扱う Lean の宣言です。証明対象は疑似コードの意味論で、CPU 上の所要時間の測定は行いません。

## 乱数源と期待値

二つの最適化は別々の `ℕ → Bool` を使います。それぞれの正規化後の頂点数を N、辺数を M としたとき、[行数の上界](GeneralMatching/Phases.lean) に基づく表の寸法は次の通りです。

| 行数 | 一行の乱数の個数 | 一個のビット数 |
|---|---|---|
| ⌊1072N / (⌊√N⌋ + 1)⌋ + 1 | 2N + M | 40(12 + ⌈log₂(M+N+2)⌉) |

1. プログラム自身が[寸法を計算](GeneralMatching/Fresh/Shape.lean)し、各最適化の開始時に表の全ビットを [`Cmd.read` で一つずつ読みます](GeneralMatching/Fresh/Read.lean)。試行に使わない行も含め、読み出し、添字計算、走査、表作成の費用を[計上](GeneralMatching/Fresh/Prepare.lean)します。実際の試行では各桁を[倍加と加算で処理](GeneralMatching/Random.lean)します。
2. [`indexEquiv` と `groupBits`](GeneralMatching/Fresh/Prefix.lean) は、先頭から連続する有限ビット列と表の全単射を与えます。公平な独立ビットの期待値は、この有限列の全組合せ上の一様平均です。先頭から一行ずつ平均を取ることとの一致は [`mean_rows`](GeneralMatching/Average.lean) で証明します。
3. [`independent`](GeneralMatching/Fresh/Execute.lean) と [`combine`](GeneralMatching/Fresh/Guarantee.lean) は、上の範囲外のビットと初期作業領域の内容が出力にも時間にも影響しないことを示します。任意のビット列での実行後も乱数源は変化しません。`streamOf` による末尾の埋め合わせは、有限平均を記述するためにだけ使います。

## 論文のどこを確かめるか

| 論文の箇所 | 主な Lean ファイル |
|---|---|
| 第 2 節　アルゴリズムの概要と着想 | [二つのコピー](GeneralMatching/Double.lean)、[印の条件](GeneralMatching/Assign/Room.lean)、[一期間の進捗](GeneralMatching/Phases.lean)、[棄却時の処理](GeneralMatching/Schedule.lean) |
| 第 3 節　主定理とアルゴリズム | [主定理](GeneralMatching/Main.lean)、[実行の仕様](GeneralMatching/Fresh/Guarantee.lean)、[入力の帰着](GeneralMatching/Reduction.lean)、[制御](GeneralMatching/Schedule.lean) |
| 第 4 節　奇集合の森と未被覆の自由度 | [双対下界](GeneralMatching/Forest/Dual.lean)、[記録の検査](GeneralMatching/Peeling/Result.lean)、[分解](GeneralMatching/Grouping/Partition.lean)、[割当て](GeneralMatching/Assign/Room.lean)、[印の選択](GeneralMatching/Marks/Code.lean) |
| 第 5 節　価格更新 | [符号付き制約](GeneralMatching/Update/Constraints.lean)、[更新式](GeneralMatching/Update/Formula.lean)、[乗数](GeneralMatching/Update/Multipliers.lean)、[一試行](GeneralMatching/Step/Run.lean) |
| 第 6 節　未被覆数の半減 | [進捗の不等式](GeneralMatching/Progress/Success.lean)、[期間の合算](GeneralMatching/Phases.lean) |
| 第 7 節　検査に失敗する確率 | [一変数の数え上げ](GeneralMatching/Perturb/Few.lean)、[失敗確率](GeneralMatching/Isolation.lean) |
| 第 8 節　停止性、正当性、総操作数 | [予算](GeneralMatching/Core/Kernel.lean)、[反復の費用](GeneralMatching/ScheduleBound.lean)、[乱数準備込みの上界](GeneralMatching/Fresh/Bound.lean)、[定数の選択](GeneralMatching/Core/Link.lean) |
| 第 9 節　強多項式性 | [辺数だけによる上界](GeneralMatching/Bits/Timing.lean)、[算術の安全性](GeneralMatching/Bits/Certificate.lean)、[記録の一致](GeneralMatching/Bits/Invariance.lean)、[ビット長の評価](GeneralMatching/Bits/Length/Measure.lean)、[中間値](GeneralMatching/Bits/Length/Trace.lean)、[有理数上での解の復元](GeneralMatching/Bits/Length/Answer.lean)、[出力長](GeneralMatching/Bits/Length.lean) |
| 付録 A　輸送と価格の復元 | [変換](GeneralMatching/Directed/Model.lean)、[最適な台の保存](GeneralMatching/Transport/Pair.lean)、[価格の復元](GeneralMatching/Directed/Offsets.lean)、[輸送定理](GeneralMatching/Directed/Theorem.lean) |
| 付録 B　増加路探索 | [初期化](GeneralMatching/Launch/Theorem.lean)、[事象の選択](GeneralMatching/Alarm/Next.lean)、[縮約](GeneralMatching/Walk/Contract.lean)、[展開](GeneralMatching/Opening/Theorem.lean)、[反転](GeneralMatching/Output/Theorem.lean)、[一歩](GeneralMatching/Walk/Works.lean)、[停止](GeneralMatching/Driver/Loop.lean)、[復元](GeneralMatching/Finish/Cleanup.lean) |
| 付録 C　再検証 | [型の表示](Statement.lean)、[公理の検査](Audit.lean)、[カーネルでの再検証](Replay.lean) |

`import GeneralMatching` は主定理に加えて、付録 A の単独の定理 `GM.Directed.transport` と価格の更新式も読み込みます。

### 証明の範囲

- 本体の証明は葉の除去と奇閉路の処理から必要な分解を直接構成します。印の同時実現可能性は容量と切断の不等式で扱い、長いマッチング列を実行時に列挙しません。
- 付録 A では整数需給と実数二成分の辞書式費用を扱います。各成分の算術と比較を個別に数えます。
- 付録 B の代表をたどる所属照会と二分木の操作を含め、一回の増加の上界は `Driver.fee h = (44 * 50000010) * (h+1)^2 * 2^h` です。正規化後の規模では $O_\varepsilon((M+N+1)\log^2(N+2))$ となります。主定理の評価には対数の二乗を含めています。
- 有理入力の証明では、[辺番号と端点を保った実数への埋め込み](GeneralMatching/Bits/Length/Input.lean)を用います。[有理数上の正当性](GeneralMatching/Bits/Length/Answer.lean)も証明しており、二つの解は入力の辺レコードをそのまま使います。

## 論文と引用情報

[論文ディレクトリ](paper/README.md)に日英の PDF、LaTeX ソース（英語版は pdfLaTeX、日本語版は XeLaTeX）、図のソースと組版手順があります。第 1 節は、実数重みに対する Gabow 法と整数スケーリング法を比較し、強多項式性の意味と奇集合の役割を説明します。第 2 節は全体の流れ、印に基づく更新回数の評価、平方根で探索に切り替える理由を図と具体例で示します。第 9 節で強多項式性を証明し、付録 C で Lean の定理と検証方法を説明します。引用には [CITATION.cff](CITATION.cff) または [BibTeX](paper/citation.bib) を使い、形式証明の再現用に参照したコミットを併記してください。

Hexagon の投稿者は Kazuki Matoya です。AI ツールの利用は[作成経緯](paper/RECORD.md#preparation-and-attribution)に記載しています。
