# グラフィック・マトロイド・パリティの Lean 形式化

**Kazuki Matoya** · [英語論文](paper/paper.pdf) · [単独で組版できる TeX](paper/paper.tex) · [要旨](paper/abstract.txt) · [主定理](GMP.lean#L70) · [解と費用を結ぶ証明](docs/Inspect.ja.md) · [検証手順](VERIFICATION.md) · [English](README.md) · [日本語の証明解説](docs/guide-ja.md) · [図入り PDF](docs/guide-ja.pdf)

[Hexagon 2612.10384](https://hexagonmath.org/2612.10384) · [保証範囲と改訂履歴](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [13本の比較](https://github.com/tomabou/math/blob/main/hexagon/README.ja.md)

論文 *A Deterministic Algorithm for Graphic Matroid Parity* に対応する Lean 4 の証明です。GitHub 上の配置先は [tomabou/math の graphic-matroid-parity ディレクトリ](https://github.com/tomabou/math/tree/main/graphic-matroid-parity) です。

[証明の参照経路をたどる日英対訳のページ](docs/proof-paths.html) を保存し、JavaScript が使えるブラウザで開くと、オフラインで読めます。最初に `GMP.main` から時間の総和を抑える補題までの 7 段階を表示します。各段階を選ぶと、その宣言の Lean 原文を読めます。[同じ経路を Lean で確かめる手順](docs/Referee.md#trace-the-stored-proof-terms) もあります。

頂点数 $n$ の無向多重グラフに、ラベルの付いた辺が $2m$ 本あります。辺は二本ずつ $m$ 対に分けてあります。選んだ対の辺が全体として森になるように、できるだけ多くの対を選びます。出力は元のラベル順に並ぶ長さ $m$ の真偽値配列です。

## 定理 1.1

単位コスト算術・比較モデルで、すべての入力を決定的に解く一つの手続きが存在し、所要時間は

$$
O\!\left(n+m\sqrt n\,\log(2n)\right)
$$

です。入力の頂点数、対の数、端点を与える前に、手続きと定数を固定します。入力は頂点数と、一対につき四個の端点を並べた配列だけです。自己ループ、平行辺、重複した対、孤立点を許します。頂点がない場合は必ず対もなく、定数時間で処理できます。

$n,m$ はどちらも入力時の個数です。論文の算法 1 の[最初の走査](docs/Screen.md) は、圧縮前の対を逆順に試します。ここで最適性を確認できなければ、この森を破棄し、[後続の手続き](docs/Timing.md) で元の入力を線形時間で圧縮して、残った対を入力順に試します。

**[`GMP.main : GMP.MainStatement`](GMP.lean#L70)** が、一般入力に対する手続きの存在、停止性、解の正当性と最大性、同じ実行の操作回数の上界をまとめて証明します。[主定理の命題](GMP/Solver/Main.lean#L19) にある一意性は、出力配列とその実行で生じた基本操作列の組について述べています。計算量はこの操作列の長さです。最適解が複数あっても構いません。

主定理はすべての入力に対して、[実行規則](GMP/Execution/Physical.lean#L51) と [評価関数](GMP/Execution/Code.lean#L54) が出力と基本操作列の両方で一致することも要求します。疎配列の読み書きには、[通常の配列で実装した手続き](GMP/Execution/Memory.lean#L26) が実際に生じさせる操作列を使います。[どの論理状態にも対応する配列が存在すること](GMP/Execution/Backing.lean#L30) も証明しました。

[閉路の定義](GMP/Cycles.lean#L33) は、同じ頂点を繰り返さない道に未使用の辺を一本足して両端を結ぶことです。長さ 0 の道に一本足せばループ、長さ 1 の道にもう一本足せば平行辺二本の閉路です。[森の特徴付け](GMP/Cycles.lean#L161) で、閉路がないことと、辺の空でない任意の部分集合に次数 1 の頂点があることが同値だと証明しています。

- [`GMP.screened`](GMP.lean#L64) は、[最初の分岐](docs/Screen.md) を直接実行できる手続きの存在を示します。判定に成功すれば、その手続き全体の出力と操作列が得られます。
- [`GMP.observable`](GMP.lean#L96) は、[四段階の判定](docs/Certified.md) を先に実行する版です。対の個数があらかじめ定めた $L$ 以下なら、必ず解と全操作列を直接得られます。対がそれより多くても、入力順か逆順の貪欲法で各連結成分の全域木ができれば成功します。
- [`GMP.guarded`](GMP.lean#L88) は、配列の範囲と除数を明示的に検査し、密配列を空の状態から一行ずつ作る手続きを与えます。[変換](GMP/Execution/Append.lean#L24) は同じ言語の命令だけを使います。[変換の定理](GMP/Execution/Append.lean#L51) はすべての入力で値が変わらず、基本操作の回数が元の 5 倍以内に収まることを示します。
- [`GMP.overhead`](GMP.lean#L92) は、構文木の各訪問と記録された各操作にそれぞれ定数の費用を加えても、元の出力と操作列に対して[同じ漸近上界が成り立つこと](GMP/Solver/Overhead.lean#L62)を示します。
- [`GMP.unit_literals`](GMP.lean#L102) は、添字定数を 0 と 1 だけから組み立てます。[同じ手続き](docs/Constants.md) が、定数を作る操作、範囲・除数の検査、密配列の初期化をすべて計上し、構文木の各訪問への定額の加算も許します。
- [`GMP.safe_access`](GMP.lean#L106) は、疎配列の内部にも同じ制限を課します。古い値がいくら大きくても、[実際にアクセスする位置](docs/Safe.md) は予約の範囲内に収まります。
- [`GMP.simplified`](GMP.lean#L110) は最初の走査の前に[入力を簡約](docs/Simplified.md)します。入力全体にかかる線形の費用と、簡約後の頂点数・対の個数から求める上界を同じ実行で保証します。
- [`GMP.compact`](GMP.lean#L119) は[簡約後に四段階の判定](docs/Compact.md)を実行し、二つの上界と操作数の等式を同じ実行に対して証明します。残る対が $L$ 種類以下なら、元の入力に何回重複していても全操作列が得られます。
- [`GMP.adaptive`](GMP.lean#L124) は、[判定の上限を入力に応じて調整](docs/Compact.md#a-growing-cutoff)します。あらかじめ $L$ を固定すると、残る対が $L+\lfloor\log_4(1+n+m)\rfloor$ 種類以下で全操作列を得られ、費用は入力の大きさに対して線形です。
- [`GMP.sensitive`](GMP.lean#L129) は初回の走査に含まれる操作を調べます。[初回の走査](docs/Locality.md)だけで少なくとも $4m$ 回の読出しを行います。全対が森をなす入力では、どの端点も一つだけ反対端と一致させれば最適マスクが変わります。
- [`GMP.scalar`](GMP.lean#L75) は次数 1 の条件で、同じ保証を多重グラフに対して述べます。
- [`GMP.safeguarded`](GMP.lean#L134) は、[範囲の検査を含む手続き](docs/Strict.md)の最適性と時間上界に加え、同じ操作列に $40m$ 個の操作が順に含まれることを保証します。全 $4m$ 個の端点を読み、読み出すたびに配列の長さを調べます。
- [`GMP.checked`](GMP.lean#L78)、[`GMP.primitive_trace`](GMP.lean#L81)、[`GMP.raw`](GMP.lean#L85) は、途中の計算量解析で用いる固定長レコード単位の定式化です。[`scalar_spec`](GMP/Execution/Scalar.lean#L129) により、主定理のように各成分の読み書きを個別に数えた場合にも、すべての入力で出力は同じで、操作数の比は手続きだけで決まる定数で抑えられます。
- [独立に書き下した命題](scripts/Statement.lean) では、端点の配置、森の条件、実行可能なすべての対集合との比較、入力時の $n,m$ による上界を一か所で確認できます。ここでも両方のコストと出力を同じ手続きから得ることを Lean で確かめます。

[手続きの構文](GMP/Execution/Code.lean#L22) には、任意の関数を呼び出す命令がありません。タプルの成分を取り出す操作も [有限の構文](GMP/Execution/Wiring.lean#L18) で表します。[実行の定義](GMP/Execution/Code.lean#L54) と [固定長レコードを使う手続きの変換](GMP/Execution/Scalar.lean#L19) には選択公理を使いません。表の構築費用と添字の大きさは [数値範囲の解説](docs/Indices.md) にまとめています。

第15節の[星形の入力族](docs/LongRun.md)では、実装の一つが上記のオーダーの時間を実際に要します。[両側からの評価](Tests/LongRun.lean#L1292)は、一つのプログラムをあらかじめ固定し、同じ実行から下界と上界を導きます。下界には、長距離探索を始めるたびに木の階層を作り直す費用を使います。

## なぜ複数の増加をまとめて扱うか

頂点 $0,1,2,3,4$ に、順に $(01,23)$、$(01,12)$、$(23,34)$ の三対を与えます。入力順の貪欲法は最初の一対を残し、後の二対をどちらも追加できません。最初の対を外して残りの二対を入れると、五頂点を結ぶ道になり、選べる対が一つ増えます。これは三対が入れ替わる長さ 3 の増加です。この例では、最初の逆順の走査だけで後の二対を選んで終了します。

同じ長さの増加を何度も見つけるため、最短増加の探索で得た表を使い続けます。論文の図 1 のように、個々には正しく、置換する行も重ならない二つの交換が、合わせると閉路を生む場合があります。そこで、各段でこれまでの交換を合わせた小行列の正則性を調べます。指定した段への射影後には余因子を元の辺高々二本で表せるため、表の更新後の成分も木を使って求められます。

[日本語の解説](docs/guide-ja.md) は、この判定、探索表を作り直す回数、長さによって変える実装、最終的な総和を順に説明します。

[図入りの解説用 TeX](docs/guide-ja.tex) は単独で組版できます。Noto Serif CJK JP、Noto Sans CJK JP と Latin Modern のフォントを用意し、別のフォルダにコピーして `xelatex -no-shell-escape guide-ja.tex` を 2 回実行してください。投稿用の [英語原稿](paper/paper.tex) は pdfLaTeX 用です。

## 検証

`tomabou/math` を取得したら、そのルートから次のコマンドで Lean プロジェクトに移動します。GitHub 用 ZIP を使う場合は、展開先から同じコマンドを実行します。

```sh
cd graphic-matroid-parity
```

以下の検証と実行例はすべて、`lean-toolchain`、`lakefile.toml`、`replay.sh` が並ぶこのディレクトリで実行します。[elan](https://lean-lang.org/install/manual/)、Bash、Git、curl 7.81 以降、tar、Zstandard、Python 3.11 以降を用意してください。

```sh
elan toolchain install "$(cat lean-toolchain)"
python3 -B .github/fetch_pins.py
LEAN_NUM_THREADS=2 bash replay.sh
```

Python の行は、固定したコミットごとに履歴を 1 段だけ取得します。この行を省くと、Lake が通常の方法で依存ライブラリを取得します。容量の実測値とローカルでの再検証手順は [再現ガイド（英語）](docs/Reproduce.md) にあります。

初回は依存ライブラリの取得にネットワーク接続が必要です。所要時間と空き容量には余裕を持たせてください。[検証手順](VERIFICATION.md) に各段階の説明があります。`bash replay.sh --check-files` でファイルの照合だけを行えます。`bash replay.sh --fresh` では、最後に空のカーネル環境から依存ライブラリを含めて再検査します。通常の `bash replay.sh` は、同名の定理に複数の証明項がある場合に追加の証明項も個別に検査します。両範囲を確認するには二つのコマンドを実行します。

プロジェクトの全ソースを改めてコンパイルするには、`.lake` がない新しいディレクトリで `LAKE_ARTIFACT_CACHE=false LEAN_NUM_THREADS=2 bash replay.sh` を実行します。これで Lake の共有キャッシュの利用を止めても、mathlib のキャッシュは取得できます。カーネルの開始状態を指定する `--fresh` は独立に指定できます。

ビルド後、次の内容の Lean ファイルで命題と依存公理を表示できます。

```lean
import GMP

#print GMP.MainStatement
#print GMP.GraphicCode
#print GMP.Execution.Code
#print GMP.Execution.Code.eval
#print GMP.Execution.Code.Executes
#check GMP.Execution.Code.executes_iff
#check GMP.Execution.Code.terminates
#print GMP.Screen.Guaranteed
#check GMP.Screen.exact_run
#check GMP.Shortcut.small
#check GMP.Shortcut.inspect_cost
#print axioms GMP.observable
#print GMP.GuardedStatement
#print axioms GMP.guarded
#print GMP.UnitLiteralStatement
#print axioms GMP.Execution.Constants.runs
#print axioms GMP.unit_literals
#print axioms GMP.Execution.Code.safe_result
#print axioms GMP.safe_access
#print axioms GMP.simplified
#check GMP.Compact.complete
#print axioms GMP.compact
#print axioms GMP.adaptive
#print axioms GMP.sensitive
#print axioms GMP.safeguarded
#print GMP.ScalarTarget
#print GMP.Target
#print GMP.Solves
#print GMP.Meets
#print GMP.Endpoints.RawTarget
#check GMP.Execution.checked_iff
#check GMP.Instance.forest_iff_no_cycle
#print axioms GMP.Execution.Code.realize
#print axioms GMP.Execution.Code.scalar_spec
#print axioms GMP.main
#print axioms GMP.primitive_trace
#print axioms GMP.raw
```

[検証記録](docs/Verification.md) には、宣言数、依存公理、二回のカーネル検査の出力、再ビルドした各モジュールの照合結果があります。`sha256sum sources.sha256` の値は論文第 16 節の値と照合できます。個々のファイルは `sha256sum -c sources.sha256` で確認できます。

[補足の検証記録](docs/Supplement.md) には、テストの証明をまとめて再検査した結果と、線形マトロイド・パリティのライブラリから使ったモジュールを別にビルドして照合した結果があります。どちらも再現用のコマンドを載せています。

## 実行例

[森と操作列を照らし合わせるページ](docs/operation-trace.html) を保存し、JavaScript が使えるブラウザで開くと、11 個の入力で初回判定を 1 操作ずつ追えます。例 4 と 5 で 343 番目の操作を見比べられます。例 3 は最適解を既に得た場合でも判定だけで停止できない理由を示します。[入力列](docs/traces/inputs.txt) と [Lean の出力](docs/traces/events.txt) は [再現手順](docs/Screen.md#read-the-observed-events) から確認できます。

頂点数の直前に `--events` を加えると、判定までの基本操作を実行順に表示できます。

```sh
lake env lean --run examples/Screen.lean 5 0 1 2 3 0 1 1 2 2 3 3 4
lake env lean --run examples/Screen.lean 5 2 3 3 4 0 1 1 2 0 1 2 3
lake env lean --run examples/Paper.lean
lake env python3 -B examples/compare_screen.py
```

最初のコマンドは `011 optimal 470` と、9 種類の基本操作の各回数を出力します。同じ三対を逆に並べると `001 continue 423` となります。後者の 423 回は [最初の分岐](docs/Screen.md) までの操作数です。手続き全体では、この後に元の入力を一般解法で処理します。

三つ目の [サンプル](examples/Paper.lean) で最適解を計算するのは、数値表を明示的に作る [`GMP.Batch.maximum`](GMP/Batch.lean#L66) の実装です。併せて、貪欲法と入力圧縮を個別に実行し、それぞれの操作数を表示します。主定理が存在を示す高速手続きは、局所表の定数が非常に大きくなり得ます。サンプルの実行時間から主定理の計算量を推定することはできません。[実行例の解説](docs/Examples.md) で全探索との照合方法も説明しています。

さらに、入力順、逆順のどちらでも貪欲法が一対しか選べない五頂点の例を実行できます。

```sh
lake env lean --run examples/Certified.lean 5 0 4 1 4 0 1 0 2 1 3 3 4 1 2 2 4
```

出力は `0110 optimal 7687 540+833+803+5511` です。中央の二対を選び、最初の三回の判定に使った操作を含めて合計 7,687 回になります。[一意性の証明](Tests/Stopping.lean) は、ほかの二対の選び方を五つの閉路で除きます。[実行の解説](docs/Certified.md) には、19 頂点の例と操作列の独立検査もあります。

この四対を三回並べて孤立点を十一個加えると、[簡約を先に行う版](docs/Compact.md)の出力は `011000000000 optimal 15466` になります。`lake env lean --run examples/Simplified.lean` で、十二対の出力を復元する操作まで含めて確認できます。

`lake env lean --run examples/Simplified.lean --compare` で[列挙の上限の違い](docs/Adaptive.md)を比べられます。十対の例で、固定版は 11,602 操作で一般手続きに引き継ぎます。入力に応じて上限を決める版では、1,024 通りの試行を含めて 771,427 操作で最適解 `0110000000` が得られます。

## 論文と形式証明の対応

[定理・補題の対応表](docs/Referee.md) から、論文で番号の付いた各主張に対応する Lean の証明を参照できます。[ページ・Lean 名の索引](docs/PaperIndex.md) からは、英語版 PDF の掲載順に TeX 原稿と Lean ソースの該当行を開けます。

| 節 | 内容 | 解説 |
| --- | --- | --- |
| 1、16 | 実行と基本操作の数え方 | [型付き手続きと操作列](docs/Model.md) |
| 2–10 | 同時交換の正当性と打ち切り後の再探索 | [道、出口、累積小行列](docs/Structure.md) · [19 頂点での二回の拡張](docs/TwoUpdates.md) · [99 頂点での再探索](docs/Restart.md) · [木の座標と更新履歴](docs/Tours.md) |
| 11–12 | 色の更新、閉歩道による削減、四端点の修正 | [比較と修正](docs/Comparison.md) |
| 13 | 順序を守って接触を見つける方法 | [同期探索](docs/Search.md) |
| 14 | 平方根に近い長さでの一括処理 | [共有座標と短いリスト](docs/Near.md) |
| 15–16 | 各手続きの合成と全長にわたる総和 | [計算量の証明](docs/Timing.md)・[31 頂点の例](docs/Quota.md) |

行列演算、集合操作、探索も [許された手続きの規則](GMP/Time/Checked.lean) から構成します。定理が扱うのは算術・比較モデルの操作数です。ビット計算量、実機のメモリ使用量、Lean の検証時間はこの評価の対象外です。

## 出典

[Lean の版](lean-toolchain)、[mathlib のリビジョン](lake-manifest.json)、[線形マトロイド・パリティの Lean 証明](https://github.com/tomabou/linear_matroid_parity_nr32/tree/e239aabf281d5200566e0c545d35a6824c868acb) を固定しています。最後のライブラリから探索と交換の定理を利用します。グラフ上の手続きとそのコストはこのパッケージで証明します。たとえば [`FrozenChart.good`](GMP/Panels/FrozenPrices.lean#L38) は、既存の [`UMP.HI.Reverse.input_level`](https://github.com/tomabou/linear_matroid_parity_nr32/blob/e239aabf281d5200566e0c545d35a6824c868acb/UMP/HIGradeBalance.lean#L64) の証明をもとにしています。ラベルの付いた位置、未処理の入口、未発見の位置に場合分けし、次のラウンドの成功を仮定せずに探索を固定した時点のレベルを評価します。

論文に組版と数学上の出典を記しています。数学的議論、形式化、執筆と検証に OpenAI Codex を使用しました。引用時は [CITATION.cff](CITATION.cff) と併せて、確認した版を明記してください。
