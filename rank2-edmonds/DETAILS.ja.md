# 形式証明の詳細案内

[概要](README.ja.md) · [論文（PDF）](paper/main.pdf) · [LaTeX](paper/main.tex) · [検証](VERIFY.md) · [English guide](GUIDE.md) · [主定理からの参照経路](checks/Routes.md)

一様な主定理の実際の依存関係は [参照経路の表](checks/Routes.md) からたどれる。例えば [`Device.searches`](Rank2/Device/Main/Search.lean#L32) は[一括削減](Rank2/Device/Batch/Compiler.lean#L60)、[局所探索](Rank2/Device/Local/Compiler.lean#L45)、[終盤の森](Rank2/Device/Phase/Done.lean#L88)の計算量を合成する。以下では、同じ数学的内容を別の方法で実装した寸法別の補足定理も取り上げる。

## 主定理と計算モデル

| 定義 | 内容 |
|---|---|
| [`Device.Image`](Rank2/Device/File/Load.lean) | 精度番号、自然数の有限列と、実行時に消去される妥当性の証明 |
| [`Device.build`](Rank2/Device/Main/Build.lean) | 復号した固定データからプログラムを作る手順 |
| [`Complete.Program.run`](Rank2/Complete/Kernel.lean) | モード・体・高さ計器・入力を受ける実行関数 |
| [`UniformResult.Statement`](Rank2/UniformResult/Statement.lean) | 一回の実行で得たランク、復元結果、計上した仕事量、高さの上界。最悪時間の上界は寸法で決まる |
| [`Pencil.Solution`](Rank2/Complete/Support.lean) | 台の包含極小性、辞書順最小性、最大次小行列式の非零単項式、拡大体上の実現点との対応 |
| [`Complete.Binary`](Rank2/Complete/Binary.lean) と [`Lengths`](Rank2/Complete/Lengths.lean) | 有理数上の入力、実行中の値、一時整数、出力、仕事量の二進長の保証 |
| [`Device.Indices.binary`](Rank2/Device/Indices/All.lean) | 同じ入力に対する主要な配列・辞書・ラベル・仕事量カウンタの桁数を含む系。対象は同ファイルで指定された添字族に限る |
| [`Online.Sim` と `Online.EC`](Rank2/Online/Program.lean) | 表の内容、高さ、仕事量に関する、論理上の手続きと実行器の対応 |
| [`OnlineLoop.available`](Rank2/OnlineLoop/Final.lean) と [`Device.Phase.equipment`](Rank2/Device/Phase/Board.lean) | 森の入口・更新・再整理・停止を含む実行器の構成 |
| [`Device.searches`](Rank2/Device/Main/Search.lean) と [`Device.verified`](Rank2/Device/Main/Price.lean) | 全段の接続、格子の準備と実行費の合成 |

`Run.val` はランクとブール配列である。配列の意味は `full=true` のときに保証される。行・列、指数、実現点は `Pencil.Solution` では存在を示す。出力する集合は変数番号の小さい順に不使用を優先した最初の台である。3 元以上の体上では記号階数が数値代入で実現できる。二元体では [例外](Rank2/Internal/TwoExample.lean) がある。

`Run.work` は高水準の単位コスト疑似コードで計上した基本操作数の上界である。入力寸法に応じた準備と実行経路の管理を含む。解析用の `Run.peak` の計器を替えても、返すデータと仕事量は変わらない。固定精度に共通の表の選択に対する計算時間は主張しない。

## サイズ別のプログラムに関する補足定理

[Rank2.main と Rank2.concrete](Rank2/Result.lean) は、寸法から決定木を用意する版の定理である。`main` の仮定は ε > 0 だけである。`program s n p m full` は [決定的な生成器](Rank2/Program.lean) が返す高水準疑似コードで、`full=true` のとき [辞書順最小の台](Rank2/Priority/Witness.lean) も返す。全ての体・全ての入力に対し、[同じ実行](Rank2/Machine.lean) から値、仕事量、中間の体元の長さを記録する。仕事量は全ての分岐を考慮した [longest](Rank2/Static/Limit.lean) 以下である。

[制限した命令](Rank2/Normal/Syntax.lean) は体元の零判定で分岐し、整数定数と固定添字の範囲を 2+n+p+m 以下とする。各算術結果を一要素の配列に書き、各オペランドを個別に読む。[翻訳の証明](Rank2/Normal/Run.lean) により、元の決定木の実行費用を w とすると費用は 16w+1+3m 以下で、ピークは増えない。有理数では約分前の整数を含む上界を [一時整数の保証](Rank2/Precision/Walk.lean) で与える。

**この版の費用の範囲**　サイズ別生成器ではサイズごとの疑似コードを準備してからの実行について所定の上界を示す。[有限生成の手順](Rank2/Uniform/Verified.lean) は非常に大きな探索になり得る。[変数の圧縮と三点探索](Rank2/Resize/Grid.lean) はこの依存を小さくし、さらに生成を計る場合の上界を示す。後者では一般に $3^{\min(m,np)}$ を含む項が残る。

### 詳細な出力を含む諸定理

[Rank2.edmonds](Rank2/Forest/Verified.lean) は `0 < ε` のみから [Target ε](Rank2/Assembly/Theorem.lean) を導く。入力は定数行列と幅 2 の因数である。$N=1+n+p+m$、$M=1+m$ とする。

| 結果 | 上界 | 定理 |
|---|---|---|
| 記号階数 | $O_\varepsilon(N^{9/4+\varepsilon}+M^{599/200+\varepsilon})$ | `Rank2.rank_only` |
| 記号階数、実現点、その点の台、最大次小行列式の行・列 | $O_\varepsilon(N^{9/4+\varepsilon}+M^{599/200+\varepsilon})$ | `Rank2.point_and_support` |
| 記号階数とそれを保つ包含極小の変数集合 | $O_\varepsilon(N^{9/4+\varepsilon}+M^{7/2+\varepsilon})$ | `Rank2.recover` |
| 上の復元に加えて最大次小行列式の行と列、実現点、非零単項式の全指数 | $O_\varepsilon(N^{9/4+\varepsilon}+M^{7/2+\varepsilon})$ | `Rank2.Exponent.speed` |
| 階数、三値の実現点、その台、最大次小行列式の行・列 | $O_\varepsilon(N^{9/4+\varepsilon}+M^{599/200+\varepsilon})$ | `Rank2.Triple.automatic false` |
| 包含極小の台、三値の実現点、行と列、最大次小行列式の非零単項式の指数と係数 | $O_\varepsilon(N^{9/4+\varepsilon}+M^{7/2+\varepsilon})$ | `Rank2.Triple.complete` |
| 定数項零の交代型での独立対最大集合と包含極小の台 | $O_\varepsilon(N^{9/4+\varepsilon}+M^{599/200+\varepsilon})$ | `Rank2.Parity.speed` |
| $N\le CM$ で $C$ が固定のときの記号階数、実現点、その点の台、行・列 | $O_C(M^{2.99999})$ | `Rank2.point_subcubic` |

[$\varepsilon=499/100000$ の場合](Rank2/Forest/Verified.lean)を取ると $599/200+\varepsilon=299999/100000=2.99999<3$ となる。最大階数は、基礎体が有限の場合も独立変数の有理関数体で定義する。[速い復元](Rank2/Forest/QuickResult.lean) では実現点の非零座標を返す。その台で最大ランクが得られるが、さらに変数を除ける場合がある。包含極小の復元ではどの一変数を除いても記号階数が落ちる。個数が最小となる集合はこの復元定理の要件に含めていない。

`Rank2.edmonds` のプログラムが返すデータはランクとブール配列で、配列の正当性を要求するのは復元モードだけである。選ぶ変数の集合は最大次の小行列式に現れる単項式の台でもある。さらに [Primal.speed](Rank2/Forest/PrimalSpeed.lean) は行と列のマスクと実現点を、[Exponent.speed](Rank2/Prime/ExponentVerified.lean) はその最大次小行列式の実際の非零単項式の指数を全て返す。いずれも上表の包含極小の台と同じ演算回数上界を満たす。

[Triple.speed](Rank2/Forest/GridSpeed.lean) は $0,1,α$ の三値だけで実現点を与える。$α\ne0,1$ を基礎体上で一つ与えるだけでよい。[Triple.automatic](Rank2/Forest/GridCanonical.lean) はこの指定も不要で、標数 2 以外なら $α=-1$ を使う。標数 2 では $T^2+T+1$ の根を使い、[Canonical.two](Rank2/Forest/GridPoint.lean) は点の表示に要する拡大の次数が高々 2 と示す。$α$ を基礎体で出力できる場合があり、[Canonical](Rank2/Forest/GridSelect.lean) の目印の値が 1 ならどちらの根を使ってもよい。[Triple.complete](Rank2/Forest/GridComplete.lean) はこの三値表現を用いて包含極小の台と [Value.Certified](Rank2/Internal/ValueSorted.lean) の係数まで出力する。

[Primal での実現点の仕様](Rank2/Forest/PrimalContract.lean) は小さい有限体を含めて一つの形式にした。基礎体上の行列 $E$ と $X_1,\dots,X_m$ を受け取る。標数零では任意の共通の対角位置から数値を読むだけでよい。一般には代数閉体への任意の埋め込みを取ると $v\ne0, Ev=v, X_i v=x_i v$ となる組 $(v,x)$ が存在し、そのような $x$ のどれを選んでも出力した台と行・列で最大ランクを実現する。小さい標数の場合、物理的な出力はこの同時固有値表示である。行列の一辺は [Primal.compact](Rank2/Forest/PrimalSpeed.lean) で $1+\lfloor\log_2(cM^2)\rfloor$ 以下、[Decodes.finite](Rank2/Forest/PrimalDegree.lean) は点全体の生成する拡大の次数が行列の一辺以下であることを示す。固有値を展開する演算は上界に含めない。ランク・台・行・列・指数はどの体でも通常の整数と真偽値配列で得られる。

この証明はサイズごとに選んだ有限プログラムの実行費用を扱う。体の元を使う決定木に還元した [Rank2.algebraic_tree](Rank2/Forest/Verified.lean) も示した。任意の体の入力に対して同じ決定木を用いる。四則、定数 $0,1$ と零比較を数え、到達しない分岐も含め深さを評価した。木の節点数の上界は指数的である。**プログラム生成の一様な時間上界を含まない。**

### サイズ別の証明で使うモデル

入力 [Data](Rank2/Pencil.lean) は $n\times p$ 行列 $A_0$、幅 2 の因子 $U_i,V_i$、$m$ 個の独立な変数である。計算する値は可換有理関数体での $\operatorname{rank}(A_0+\sum_i X_i U_i V_i)$。復元時は [Optimal と Witness](Rank2/Certificate.lean) が成立するマスクを返す。すなわち記号階数を保つ包含極小の集合で、最大階数と同じサイズの小行列式に現れる非零係数の単項式の台でもある。別の最適化問題に固有の復号規則は仮定しない。

[Code.run](Rank2/Machine.lean) が値、仕事量、体元の最大ビット長の計器を同時に定義し、[Run.Meets](Rank2/Machine.lean) が三条件を一つの実行に課す。配列はハンドルで、添字を計算し一つの要素を読み書きする。整数の添字を体元に再解釈する命令はない。定数、スカラーの加減乗算、零判定、添字演算と分岐を課金し、除算は零確認を含む 2 単位である。配列の作成は要素ごとの計算と添字・書込みの 2 単位を合算する。`Code.run_same` により高さ計測は値・時間に影響しない。分子と分母についての符号込み最大二進長を高さとし、代数入力の全成分の高さの和に 1 を足した [inputLength](Rank2/InputLength.lean) を用いる。

この系列の定理は各サイズで決定的な高水準プログラムが存在する形を採る。体、等号判定の実装、データを与える前に同じコードを選ぶ。行列積の固定公式、添字の静的な振り直し、拡大体で使う有限表の**プログラム生成**に要する一様な時間はこのモデルの測定外である。表からのデータ取得と体元への変換はコードの実行に含める。存在証明から [有限生成器の証明](Rank2/Uniform/Verified.lean) を介して、Lean で評価可能な生成器を得る。

### 入口

| 定理 | 示している内容 |
|---|---|
| [MM.fast](Rank2/Integral.lean) | 整数係数の恒等式を基本演算の積に展開し、矩形積の時間と高さを評価 |
| [elimination、preprocessing](Rank2.lean) | 正方形消去と幅 2 の圧縮を $O_\varepsilon(N^{9/4+\varepsilon})$ で実行 |
| [gap_formula](Rank2/Generic.lean)、[Transfer.pivot_update](Rank2/MovePivot.lean) | 階数差の伝達式と選択逆行列の更新 |
| [Extension.synthesize](Rank2/Extension/Synthesis.lean) | 相異なる体元を仮定する探索を任意体の基本演算に変換 |
| [Fast.multiply](Rank2/Fast/Convolution.lean)、[Fast.multipoint](Rank2/Fast/Multi.lean) | 畳込みと多点評価を $O_\varepsilon(n^{1+\varepsilon})$ で実行 |
| [Fast.avoidance](Rank2/Fast/AvoidBound.lean)、[Fast.separation](Rank2/Fast/Separation.lean)、[Fast.labels](Rank2/Fast/LabelBound.lean) | 一変数条件の同時回避、非零行を生かす列の構成、体元の等値類番号付け |
| [Merge.pairs と Merge.many](Rank2/Merge/Many.lean) | 順序積を含む二組の非零条件の合流と多数の分母の同時保護 |
| [Reach.structure_proof](Rank2/Reach/Rows.lean)、[Reach.speed](Rank2/Reach/Speed.lean) | 二点の変位による分離と短い生成元、三乗の小差探索を仮定した六乗の局所到達計算 |
| [Local.Source.pair と Local.Source.cross](Rank2/Local/Fail.lean) | 制限を拡張したときの先頭係数の衝突と交差 |
| [Keys.compress_ok](Rank2/Index/Right.lean) | 二列の構成費用、任意の制限について消去空間を保つ保証 |
| [Square.speed](Rank2/Reduce/Speed.lean) | 停止探索から局所消去空間を取り出す償却時間と高さの上界 |
| [Layout.publish_ok](Rank2/Reduce/Record.lean) | 空き位置を除去し、採用する式の出所と係数を保持 |
| [History.Shelf.Ready.posted](Rank2/History/Post.lean) | 照会回数に応じて森を保存し、容量・包含・償却不変量を維持 |
| [History.Shelf.ask_ok](Rank2/History/Answer.lean) | 旧点と試験列の配列を読み、任意の制限の拡張を一回実行 |
| [History.batch_ok](Rank2/Register/Batch.lean) | 一巡分の制限を増分ごとに登録し、使用した履歴の深さと費用を評価 |
| [Jobs.Valid.balance](Rank2/Family/Jobs.lean)、[Progress.finish](Rank2/Retain/Pass.lean) | 三種類の照会の件数評価と、成長・検査条件からのランク上界 $K\Delta\le32m$ |
| [grid_complete](Rank2.lean) | 任意体上の無条件の決定的な解法。時間は $O_\varepsilon(N^{9/4+\varepsilon}+3^m M^{9/4+\varepsilon})$。台は要素数も最小 |
| [Tree.edits_ok](Rank2/IndexTree/List.lean)、[Tree.many_ok](Rank2/IndexQuery/Multi.lean) | 比較木の更新と、多数の行対に対する除外集合付き検索 |
| [Lens.ask_ok と Lens.end_ok](Rank2/Probe/Ask.lean) | 転置した小区画での成長・交差・端末の検査 |
| [first_stage](Rank2/Assembly/Batch.lean) | 階数差 2 を解く `Stage.Warm (1/2)` から、差を $2m$ から $O(M^{0.995})$ に下げる段階を導く |
| [Lens.disable_ok と Lens.bake_ok](Rank2/Dead/Refresh.lean) | 交差に使った等式と巡回の前後で変化した列を更新 |
| [Chase.detect_ok](Rank2/Catch/Find.lean)、[Sweep.collide_ok](Rank2/Minimum/Pay.lean) | 先頭係数から作る候補の成分を対数回調べて、衝突から制限を一つ抽出 |
| [Round.pass_ok](Rank2/Cued/Pass.lean) | 全成分を一巡し、妥当な制限の列を返す。保持区画の探索・衝突・更新を計上 |
| [Cycle.repeatPass_ok](Rank2/Cycle/Loop.lean)、[Verify.conclude_ok](Rank2/Prove/Pay.lean) | 全巡の合成、元の行と列に対する改善点構成 |
| [Improve.program_ok](Rank2/Begin/Compute.lean)、[Improve.wins](Rank2/Begin/Contract.lean) | 初期化から終了までの局所改善の正当性と費用。部品の供給と上界は引数 |
| [pivotLocal](Rank2/PivotLocal/Stage.lean) | 一回の局所改善から階数差 $O(M^{0.995})$ を $O(M^{0.72})$ に下げる三段の反復 |
| [Local.Improve.speed](Rank2/LocalSpeed/Speed.lean) | 局所探索を消去空間の構成、制限の履歴と再検査から組み立てる |
| [Prime.speed_all](Rank2/Prime/Speed.lean) | 素グラフの場合の内部判定と高々 5 頂点の証人構成 |
| [Expose.Device.speed](Rank2/Forest/ExposureSpeed.lean) | 変位により星形の判定条件を満たす点または破れを見つける |
| [Internal.witness_speed と decision_speed](Rank2/Internal/SpinSpeed.lean) | 内部の増階点を構成する仕事量と判定だけの仕事量 |
| [Audit.charged](Rank2/Internal/AuditCharged.lean) | 内部判定に使う有向森の構築と経路の再構成等のグラフ処理も課金 |
| [Forest.Transfers](Rank2/Forest/Complete.lean) | 森の探索、局所消去空間の計算、小差・中差の進行 |
| [from_prime](Rank2/Forest/FromPrime.lean) | 二点の代数と内部の探索を接続し、ランクと復元の全段を合成 |
| [edmonds とその系](Rank2/Forest/Verified.lean) | 上の数値上界と正当性、通常の代数決定木への移行 |

### 復元と基礎体

[Delete.lean](Rank2/Assembly/Delete.lean) で変数を一つずつ除く試行と成功・失敗の不変量を示し、[Launch.lean](Rank2/Assembly/Launch.lean) で最初の検索から復元までを合成する。現在の点で一変数を零にしてもランク低下は高々 2 なので、各試行は差が 2 以下の問題に帰着する。元の大きな入力の前処理は一度でよい。試行は $m$ 回で、一回 $O_\varepsilon(M^{5/2+\varepsilon})$ である。[Budget.lean](Rank2/Assembly/Budget.lean) が演算数の合成、[Peak.lean](Rank2/Assembly/Peak.lean) と [Rational.lean](Rank2/Assembly/Rational.lean) が全段のビット長の合成を扱う。

[ThreeGrid.lean](Rank2/Internal/ThreeGrid.lean) には、相異なる 3 元があればそれらを座標に使う評価点で記号階数を実現できるという存在定理がある。包含極小の台を固定すると、残存変数には任意に指定した相異なる 2 非零元だけを使ってよい。[TwoExample.lean](Rank2/Internal/TwoExample.lean) の $\mathbb F_2$ 上の $\operatorname{diag}(x,1+x)$ は記号階数 2 かつ基礎体点の最大階数 1 の反例である。

[PrimalSeek.lean](Rank2/Forest/PrimalSeek.lean) は復元後の点を取り出す。[PrimalMinor.lean](Rank2/Forest/PrimalMinor.lean) はその点で選択逆行列を走査し、非零の行と列から対象の小行列を特定する。[PrimalEigen.lean](Rank2/Forest/PrimalEigen.lean) と [PrimalSmall.lean](Rank2/Forest/PrimalSmall.lean) は拡大体上でのシミュレーション後に点全体を一貫して読めることを示す。

[ExponentSpeed.lean](Rank2/Prime/ExponentSpeed.lean) は選択した小行列式の指数反転を用いて復元を基礎体上でもう一回行う。[Exact](Rank2/Prime/ExponentExact.lean) の出力は各座標が $0,1,2$ の指数配列で、選んだ最大次小行列式の非零係数に対応する。係数の値自体を一つの行列式に表す [恒等式](Rank2/Prime/ExponentIdentity.lean) もある。

### 入力表示

[AuditDense.lean](Rank2/Internal/AuditDense.lean) は $m+1$ 枚の密な行列を入力する場合の下界を別に示す。係数がすべて階数 1 以下と約束されても、全零入力と一成分だけ変えた入力を区別するために $(m+1)np$ 以上の仕事が必要となる。したがって $n=p=m$ での三乗未満の上界には入力表示の区別が不可欠である。
