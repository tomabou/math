# 証明の読み方

## 第2版で追加した有理数入力の評価

[WLMI.lean](WLMI.lean) の **`WLMI.uniform_rational`** は、任意体上の演算回数と有理数入力でのビット長を一つの定理にまとめています。証明の順序は `uniform_trace` → `uniform_rational` → `uniform` です。最後の `uniform` は算術計算量と正当性を取り出した定理です。

### 量化の順序

1. 定数 `C, d, D, M, e` と一つの有限なコンパイラ `p` を選びます。`p` は寸法 `(r,n)` から乱数の配置と命令木を生成します。この準備の演算回数も全体の費用に入ります。
2. 任意の寸法、任意の体、二つの入力行列と任意の実重みを与えます。`N = max 1 n`、`R = max 1 r` とすると、どの乱数列でも正解を返し、費用は `D N R³` 以下です。公平ビットに関する期待費用は `C N R √R ⌈log₂(2R)⌉ᵈ` 以下です。これらの上界に数値の桁数は現れません。
3. 有理数行列 `A, B` と有理数重み `w` に対しても、同じ `p` が生成した命令木を使います。[`x = WeightBits.input A B w`](WLMI/WeightBits/Policy.lean) では `w` を実数に埋め込みます。算術計算量と正当性に加えて、すべての乱数列 `ξ` で **`History.BinaryRun p x ξ (M · ℓ^e)`** が成り立ちます。試行が途中で打ち切られたり、検算で棄却されたりする場合も含みます。

ここで `ℓ = 1 + r + n + matrixBits A B + weightBits w` は[明示的に書いた入力の長さ](WLMI/History/Inputs.lean)です。二つの行列の全成分と全重みについて、[既約分子の絶対値と正の分母の二進桁数](WLMI/WeightBits/Policy.lean)を足します。0 は 1 桁とします。行と列の区切りも含むため、片方の寸法が 0 の場合にもこの式を使えます。入力の符号や区切りの符号化による差は定数倍の範囲です。

### どの値のビット長を測るか

[`History.BinaryRun`](WLMI/History/BinaryRun.lean) の各項を、実行の順に読むと次のようになります。

| 対象 | 上界の意味 |
|---|---|
| `setupDigits` | [準備中の各記録](WLMI/WeightBits/SetupBits.lean)について、記録した数値のうち絶対値が最大のものの桁数を抑えます。 |
| `sourceDigits`, `literalDigits` | [乱数配列の寸法と生成した命令木に埋め込まれた数値](WLMI/WeightBits/SetupValues.lean)を抑えます。反復回数や時間制限も含みます。 |
| `argument`, `result`, `finalValue` | 記録された各基本命令の引数と結果、および本体の返り値の中の各スカラーを抑えます。配列、対、リストなどの内部も対象です。 |
| `totalDigits` | 準備の各記録の最大値の桁数と、本体の各記録について引数か結果から一つずつ選んだ値の桁数を合計します。どの選び方にも同じ上界が使えます。共有配列全体を参照のたびに複製する費用は加えません。 |

[`BinaryRun.at_event` と `BinaryRun.returned`](WLMI/History/Numerals.lean) を適用すると、体の値については符号付きの既約分子と正の分母の桁数の和が `M · ℓ^e` 以下と読めます。実数型の値についても、それが有理数の埋め込みであることと同じ桁数評価を得ます。整数には符号を含め、自然数には通常の二進桁数を用います。

[命令の記録](WLMI/History/Journal.lean)は最後の 1 刻みで確定します。例えば、逆元計算の予算が 1 刻みだけなら結果は使われず、記録も残りません。2 刻みあれば完了し、続く命令が時間切れになっても逆元計算の記録は残ります。[入れ子の時間制限の例](tests/RationalCases.lean)も参照してください。[記録を付けた実行](WLMI/History/Interpreter.lean)から記録を消すと元の実行に戻ります。`uniform_trace` では、準備と本体を合わせた記録数がその乱数列での実際の費用以下であることも示します。

### 局所的な評価を主定理までつなぐ

演算回数だけからビット長の上界は出ません。例えば、2 から始めて `t` 回二乗すると、結果は `2^t + 1` 桁になります。[この命令列の例](tests/RationalCases.lean)と対比しながら、次の順で実際のプログラムに対する証明を追えます。

1. [`Setup.prepared_sourced`](WLMI/ThreadBits/PreparedSource.lean) で、算術計算量の仕様を満たすコンパイラを選びます。[準備中の上界と寸法による分岐](WLMI/SetupHeight/Prepared.lean)に加え、どの細長い行列積を生成するかを示す `Sourced` も同時に得ます。
2. [三つの標本生成法](WLMI/Extension/AllTapes.lean)は、有理数上ではどの乱数列でも異なるビット列を区別します。第2の方法は混合した値が 0, 1, −1 のときに底を 2 に直します。第3の方法は標数 2 以外で係数を `4a+2` に変え、有理数上ではアイゼンシュタインの判定法で既約性を得ます。選ばれた公式に至るまでの[係数の検査](WLMI/FormulaBits/Validation.lean)も評価します。
3. [再帰中の小行列式](WLMI/Height/Lineage.lean)、[消去](WLMI/PivotBits/Actual.lean)、[遅延更新](WLMI/PivotBits/Delayed.lean)、[行列積](WLMI/ProductBits/Products.lean)、[重みの演算](WLMI/WeightBits/Execution.lean)を調べます。[FieldHeight.Retained](WLMI/FieldHeight/Retained.lean) の入力長の6次式による評価は、主たる再帰で保持する行列や因子の有理数座標に使います。消去中などの一時的な値には別の評価を使います。
4. [`Indexing.supply`](WLMI/NumberHeight/Supply.lean) は、呼び出し時の値の大きさに多項式上界を与えると、コンパイラが実際に選ぶ両方向の行列積の内部にも多項式上界を与えます。次項の [`Digits.uniform`](WLMI/ColorHeight/AllTerms.lean) とここで得た評価を [`Sourced.closed`](WLMI/NumberHeight/Whole.lean) が組み合わせます。
5. [第1・第2の方法](WLMI/ThreadBits/RuntimeDirect.lean)と[拡大体の元を座標で表す第3の方法](WLMI/ThreadBits/RuntimeField.lean)に適用します。[`ClosedBound.candidates`](WLMI/ThreadBits/RuntimeCandidates.lean) が時間制限付きの3候補について `Setup.CandidateBound` を証明します。これは主定理の証明内で得られる中間結果です。
6. [各分岐の合成](WLMI/SetupHeight/Composition.lean)で、[横長入力](WLMI/WideBits/Trial.lean)、[縦長入力の縮約](WLMI/SetupHeight/TallFinish.lean)、検証、再試行、[決定的解法](WLMI/SetupHeight/Simple.lean)を接続します。[`Sourced.polynomial`](WLMI/NumberHeight/Whole.lean) で実行全体の [`PolynomialBits`](WLMI/History/Polynomial.lean) を得て、最悪演算回数と合わせて[桁数の合計](WLMI/History/Total.lean)も抑えます。

### 各桁の反復と行列積の選択

重みの尺度を変えながら桁ごとに価格を更新する部分には、問題の寸法に応じて三つの実装があります。実数の二進展開を直接読み出す命令は使いません。どれも探索が失敗した乱数列を含めて評価します。

* **密行列の場合**は、[同じ乱数列を使う反復](WLMI/ColorHeight/GuardShared.lean)を通して、第1の表のピボット操作を一つの履歴として追います。第2の表の各列は零ベクトルか標準基底ベクトルです。[正規化](WLMI/ColorHeight/GuardNormal.lean)では各非零列と同じ列が選択列に現れます。選択した小行列 `M` が特異でも、一般化逆行列 `B` の性質 `MBM = M` と `BM` のピボット条件を使って、第2の表の列に関する性質を保ちます。
* **因子表示を使う小規模な場合**は、[実際の命令列](WLMI/ColorHeight/GuardWarm.lean)を使って反復の費用を評価します。積の構成に使う寸法の上界を緩めても命令列が変わらないことを示し、実行の評価には実際の寸法を使います。
* **組数が階数に比べて大きい場合**は、[`Menu.program` が選ぶ各処理](WLMI/ThreadBits/EpochMenu.lean)と[それを反復する外側のループ](WLMI/ColorHeight/GuardRound.lean)の両方を扱います。価格更新の回数には直接の評価もあります。探索の一歩で記録できるのは高々一つの記号で、[記録の再生](WLMI/ColorHeight/TimeStack.lean)で記号一つにつきスタックに追加する要素は高々一つです。[スタックから要素を一つ取り出す処理](WLMI/ColorHeight/TimeUndo.lean)では、第2の価格配列の各成分が増える量は 0 か 1 です。したがって、この呼び出しでの組数を `n`、幅を `k` とすると、[`Menu.program` の一回の呼び出し](WLMI/ColorHeight/TimeEpoch.lean)で増える量は各成分につき `(6n+1)(2k+4)²(3n+1)` 以下です。第1の価格配列と費用ベクトルは変わりません。

[三つの実装の上界](WLMI/ColorHeight/ClockAll.lean)を再帰中の全寸法で共通に使える形にします。[`stockFee_poly` と `totalFee_poly`](WLMI/ColorHeight/EnvelopeMenu.lean) が、それぞれ細長い行列積に渡す入力の大きさと、その積の内部の上界も組み込んだ全体の評価を与えます。前者を先に示すので、積の内部の評価を求めるのに全体の上界を仮定する必要はありません。

### 算術時間とビット時間

Lean が扱う時間は算術モデルでの費用です。例えば、有理数の乗算は基本演算一回として数え、同時にオペランドと結果の桁数を抑えます。[論文第11節の結び](paper/binary.tex)では、整数演算、約分、比較、記憶領域へのアクセスまで含めて多テープ・チューリング機械で模擬する議論を加え、すべての乱数列で最悪ビット時間も `ℓ` の多項式になると結論します。このシミュレーション自体は Lean で形式化していません。

## 主定理から実行まで

[WLMI.lean](WLMI.lean) で任意体上の正当性と算術計算量を導く部分は、次の四段階です。

1. [`Setup.prepared_sourced`](WLMI/ThreadBits/PreparedSource.lean) が入力寸法を受け取る有限プログラム `p` を構成し、準備の費用と、生成した命令木が満たす仕様 `Implements` を得ます。ここで選んだ `p` をビット長の証明でも使います。
2. [solution](WLMI/FullRun.lean) が、体と行列を与えたときの命令木の実行にこの仕様を適用します。大きな宇宙の体に対しては、有限個の入力成分が生成する部分体を使って証明を移します。[FiniteScalars](WLMI/Transfer/FiniteScalars.lean) と [MoveRun](WLMI/Transfer/MoveRun.lean) のこの議論は証明内だけで行います。体の埋め込みで出力のラベル、乱数列、実行費用が変わらないことを使います。
3. [report_run](WLMI/ReportRun.lean) が実際の入出力を含め、各乱数列での最適性、最悪費用、平均費用を得ます。
4. [setup_bound](WLMI/PreparationBound.lean)、`ioTime_le` と [total_bound](WLMI.lean) が準備、実行、入出力の費用をまとめます。途中の整数上界には `root r = ⌊√r⌋+1` を使い、正の `r` で `root r ≤ 2√r` により定理の実数の式に直します。

[Audit.lean](Audit.lean) では、所属配列から選んだ添字を `Finset` として読み、二つの `LinearIndependent`、小行列式の積、重みの和、集合の大きさだけで三つの目標を書き直しています。期待時間は各乱数列での費用の総和を `2^bits` で割った形です。この仕様を [Spec](WLMI/Spec.lean) の定義と照合し、`WLMI.uniform` と `tape_size` から導きます。

## 実行の疑似コード

以下の各行に対応する定義は [run](WLMI/ReportRun.lean)、[drive](WLMI/Language/Direct.lean)、[Tree.schedule](WLMI/Language/InterpretTree.lean) です。`eval` は基本操作をたどり、得た値と操作数を一緒に返します。時間は解析用の成分で、算法が時計の値を無料で取得する命令はありません。

```text
run(p, x = (A, B, v), w)
    ((draw, tree), t₀) ← Gen.run(p, (r, n))
    (u, t₁)            ← eval(Ingest.load(x))
    (z, t₂)            ← eval(Draw.sample(draw, w))
    (y, t₃)            ← eval(Tree.schedule(tree, pair(u, z)))
    (answer, t₄)       ← eval(Readout.emit(r, n, y))
    return (answer, t₀ + t₁ + t₂ + 1 + t₃ + t₄)
```

`+1` は `drive` で入力と乱数の対を作る費用です。`expectation` はこの費用全体についての有限平均です。平均値を計算するためにすべての乱数列を列挙する処理は算法に含まれません。

[run_cost](WLMI/ReportRun.lean) は、正当性や計算量の仮定を一切置かず、どの有限プログラムにも成り立つ費用の等式です。[Audit.lean](Audit.lean) の二つ目の例では、入出力の費用を寸法の多項式まで展開し、本体の費用から乱数の生成も分けて、上の疑似コードと同じ合計になることを検査します。

停止性は、有限の構文と自然数による再帰で定義された全域関数 `run` が、すべての乱数列で最悪時間の上界を満たす形で示しています。`Audit.lean` の三つ目の例は、実行を任意の有限の予算 `b` で止める追加検査です。入力の読み込みから本体までを `watch` で監視した場合、結果が得られるのは `(run p x w).2 ≤ t₀ + b + t₄` のときに限り、その解は `(run p x w).1` と一致します。`t₀` と `t₄` は別に計上した準備と出力の費用です。ここでの監視は検査用です。算法自体が試行に使う時間制限の費用は `t₃` に入ります。

## 何を一単位と数えるか

* [SetupOps](WLMI/Language/SetupOps.lean) と [SetupRun](WLMI/Language/SetupRun.lean) の `Compiler` は寸法の二つの添字だけを受け取ります。定数、添字の算術、比較、分岐、反復、二分再帰、命令木と乱数配置の構築を持つ帰納型です。`Gen.ticks` は各ノードを作る費用を固定します。二分再帰では両方の子を数えます。入力の大きさに依存する外部の命令表は与えません。
* [Skeleton](WLMI/Language/Skeleton.lean) の `Instruction` と `Tree` が本体の閉じた構文です。[Instructions](WLMI/Language/Instructions.lean) に全基本操作と固定費用があります。体の逆元は零の場合に零を返すように拡張し、零判定を含めて 2 単位です。体上の等値判定として命令に現れるのは零との比較だけです。重みは独立の実数型で、加減乗算、逆数、順序比較を使います。
* 配列と部分木は作成済みのものへの参照を共有します。`read` は一要素を読み、`fill` と `stream` は各要素の計算に加えて、添字、ループ判定、書き込みの 3 単位ずつと終端 1 単位を数えます。`colors` と `entries` は同一の対の配列を二通りに添字付けします。`pack` と `unpack` は実数と整数の**対**を辞書式順序の型に変換するだけで、型を消すとどちらも恒等写像です。整数にベクトルを詰めたり、配列を一命令で比較したりする処理は使いません。
* [IndexedCost](WLMI/Products/IndexedCost.lean) は添字の積、商、剰余によるアドレスの計算を数えます。例えば [ClassMark](WLMI/Blocking/ClassMark.lean) の `binaryCode` は高々 `2n` 個の端点の順位を二進展開します。商と剰余で一桁ずつ取り出し、`l` 桁で `100(l+1)` 以下の費用を証明します。
* [SetupStart](WLMI/Generator/SetupStart.lean) の `Ix` は、準備中の添字を求めるプログラムと、その値の二進桁数に対する上界 `Bits` を組にしています。[SetupCode](WLMI/Generator/SetupCode.lean) の `Ix.pow` は必要な回数だけ乗算を繰り返します。[BandWord](WLMI/Circuits/BandWord.lean) の `NatG.pow` でもループで積を取り、表の大きさで値を制限します。体の元や実重みから桁列を抽出して添字に変換する命令はありません。
* [Clock](WLMI/Language/Clock.lean) の `Log.step` は次の一歩を遅延させます。`Log.watch` は残り予算が尽きたら続きに進みません。`eval_watch` は、監視される部分の完走費用が `t`、予算が `b` のとき監視込みで `3 + 3 min(t,b)` になることを証明します。外側の `alarm` はさらに 2 単位を取ります。
* [Ingest](WLMI/Ingest.lean) は各行列成分と重みを読み込み、[Readout](WLMI/Readout.lean) は各解について列ごとに `r` 個のラベルを走査し、所属を表す配列を作ります。前者の費用は `9 + 2r(5+4n) + 4n`、後者は `9 + 3(1+n(4+6r))` です。両者の和は `73 max(1,n) max(1,r)` 以下です。
* [RawTape](WLMI/Random/RawTape.lean)、[Random](WLMI/Random/Random.lean)、[DrawRun](WLMI/Random/DrawRun.lean) が乱数の直積と各ビットの読み出しを定義します。`tape_size` は標本数が `2^bits` であることを示します。使用する乱数はすべて最初に用意し、使わなかった分の費用も払い、全標本を等確率とします。[Audit.lean](Audit.lean) では乱数生成費用がビット数以上であることと、本体の各基本命令が 1 または 2 単位、準備用の各基本命令が 1 から 4 単位であることも検査します。

証明中では型付きの [Cmd](WLMI/Language/Model.lean) や、値と上界を証明付きで持つ `Build` を使います。`Cmd.schedule_eq`、[型消去の証明](WLMI/Language/InterpretRun.lean)、[Twin.exact_cost](WLMI/Language/Direct.lean) が、型付きの計算と本体の実行について乱数の対応、返り値、費用の一致を示します。[Meter](WLMI/Language/Meter.lean) の `Build.limit` は既に証明した上界を緩める操作で、実行するプログラムを変えません。例えば、一つの基本操作には共通の上界 2 も使えますが、`run` の返す値にはその命令の実際の費用が入ります。`stage_code` や `mirror_code` を処理するメタプログラムは証明項を作るために使います。これらは入力を解く際には呼び出されません。

## 寸法による場合分け

[StageDimensions](WLMI/Generator/StageDimensions.lean)、[StageSizes](WLMI/Generator/StageSizes.lean)、[StageTrials](WLMI/Generator/StageTrials.lean) が各分岐のプログラムと費用を組み立てます。

| 条件 | 実行内容 |
|---|---|
| `r = 0` または `n = 0` | [BlankInput](WLMI/Reduction/BlankInput.lean) で空集合を処理します。サイズ 0 の共通基底は存在します。 |
| `0 < n < r` | [TallRate](WLMI/Reduction/TallRate.lean) で各行列を行ブロックに分け、列の独立性を保って正方の問題に縮めます。サイズ `r` の基底は存在しません。 |
| `0 < r ≤ n` かつ `n > r⁶` | [Wide](WLMI/Reduction/Wide.lean) でブロックごとにソートし、テンソル列の集約を使って列を選別します。制限した問題を解いて、得た証明書を元の全列で検査します。 |
| `0 < r ≤ n ≤ r⁶` | [Universal](WLMI/Trials/Universal.lean) の `threshold` との比較で、決定的な方法だけで所定の上界を満たすときはその方法を使います。残りは以下の試行を使います。 |

横長の場合の選別は [Aggregate](WLMI/Reduction/Aggregate.lean) と [Gate](WLMI/Reduction/Gate.lean) を参照してください。重みによる順序で不可欠な列を押さえ、乱数でマスクした和を行列積から求めます。検査の正当性は選別の成功確率に依存しません。ブロックの大きさは `r` の多項式で、全列を一度にソートする費用に由来する `log n` は上界に現れません。

## 一試行と失敗処理

通常の大きさで乱択を使う分岐の本体を以下に示します。配列 `z` には [Draw.sample](WLMI/Random/DrawRun.lean) で既に費用を計上した全試行のビットが入っています。命令木の生成時に試行回数 `L` と一候補の予算 `b` を決めます。

```text
cutoff(x, z)
    ans ← none
    for i = L−1, …, 0
        if ans = none
            (s, z₁, z₂) ← z[i]
            M ← single(サイズ優先の目的で x を補う(s), z₁)
            F ← single(元の重みで x を補う(s), z₂)
            if M と F がともに検査を通過
                ans ← some(finish(M, F))
    if ans = none
        return deterministic(x)
    return ans の内容

single(y, u)
    for a in [倍加, 混合, ランダムな関係式]
        c ← alarm(b, a を用いて y と u の対応部分から候補を作る)
        if 時間内に c が得られた
            v ← 元の体で c の基底と価格を検算する
            if v が合格
                return some(v の列ラベル)
    return none
```

ループの方向と分岐は [batch と retry](WLMI/Random/Runtime.lean)、[merge](WLMI/Random/EitherTrial.lean)、[duo と shared](WLMI/Random/Shared.lean) に合わせています。横長の分岐では、同じ `cutoff` の一試行を [Wide](WLMI/Reduction/Wide.lean) の `trial` に置き換えます。`deterministic` は目的のどれかが解けなかったことを示す値を受け取らず、元の入力からすべての解を求め直します。

1. [DummyCount](WLMI/Trials/DummyCount.lean) と [SharedGoals](WLMI/Trials/SharedGoals.lean) で補助列を用意し、サイズ優先の重みと元の重みの二通りの目的を扱います。前者の解のサイズでサイズ `r` の基底の存在も判定します。両目的で補助列を共有し、その後の乱数は独立に用意します。
2. [Single](WLMI/Trials/Single.lean) の `single` は、1 からの倍加、入力成分のランダムな混合、素数次数のランダムな関係式、という三通りの標本生成法を組み合わせます。体の標数を入力として受け取る必要はありません。第3の方法の係数を決める際に、体の中で 1+1=0 かを判定します。[RollTrial](WLMI/Extension/RollTrial.lean) は補助的な元を入力体上の配列で表現します。関係式が望ましい性質を持たない試行にも時間制限をかけます。
3. [StageEntry](WLMI/Generator/StageEntry.lean) と [OuterCandidate](WLMI/Trials/OuterCandidate.lean) が候補生成を組み立てます。[Screen](WLMI/Trials/Screen.lean) は候補を元の体で検算し、通過したものだけを採用します。片方でも解が得られなければその試行は失敗です。一試行の失敗を表す `none` と、最終出力で共通基底の不存在を表す `none` は異なります。
4. [Runtime](WLMI/Random/Runtime.lean) の `Success p x m` は一試行の成功確率が少なくとも `1/m` であることを標本数の不等式で表したものです。横長の分岐では `m = 2`、通常の試行では補助次数を `q` として `m = 2(8q)²` を使います。[RetryBound](WLMI/Trials/RetryBound.lean) で後者を `log²(2r)` の定数倍で抑えます。
5. `rounds m r = 2m ⌈log₂(2r)⌉` 回分の独立試行を用意します。`amplify` により全試行が失敗する確率は `1/(2r)²` 以下です。その場合の決定的な増加路法の費用は [deterministic_bound](WLMI/Fallback/SolverCost.lean) により `96000 n r³` 以下で、期待時間への寄与は `24000 n r` 以下です。`cutoff_exact` は失敗した試行も含めた費用で両方の上界を示します。

## 任意の実重みで再帰が進む理由

この段落では、補助問題の組数を `m`、赤の階数の上界を `a` とします。各組には二つの端点があります。価格 `z` の端点差は [diff](WLMI/Pairs/Bonds.lean) の `z(i,true) − z(i,false)` です。残差 `w − diff z` の絶対値が尺度 `ρ` を超える組が [outliers](WLMI/Weights/ChainCost.lean) です。[Policy](WLMI/Weights/Policy.lean) の `Answers` は、許容誤差 `τ` に固定の係数を掛けた量で残差と双対条件を管理します。最上位で `τ = 0` とすることで実数の重みに対する正確な結果を得ます。

一回の分割でどれだけ進んだかを測るため、各端点 `e` を含む同価格クラスを `Cₑ` とし、全端点について `⌈log₂ |Cₑ|⌉` を足します。[Scales](WLMI/Weights/Scales.lean) の `potential_le` は `2m ≤ 2^J` のときこの値が `2mJ` 以下であることを示します。`plan` は例外数の予算を倍増しながら尺度を選びます。`GoalScale.step` は継続する場合に、分割後のポテンシャルが少なくとも `k+1` だけ予算 `H` を下回ることと、例外数がその差の `2 × Ball.quota J` 倍以下であることを同時に与えます。この不等式を使って、どの射影を選択したかに応じて費用を合算します。

[LongSolve](WLMI/Recursion/LongSolve.lean) の `solve` は `m¹⁰ ≤ a¹¹` なら [LocalTheorem](WLMI/Recursion/LocalTheorem.lean) の手続きに渡します。それ以外の場合は [LongRisk](WLMI/Recursion/LongRisk.lean) の `Region.smaller` により、子の組数に縮小係数 `u` を掛けても元の組数を超えません。`m ≤ a uⁱ` の指数 `i` を一つ減らして再帰でき、外側のこの縮小は高々100回です。桁ごとの反復、分位点の探索、試行回数はそれぞれ別に評価します。

最終的な価格証明書は [Seal](WLMI/Weights/Seal.lean) で、選択が横断基であること、価格差が重みに等しいこと、交換可能な端点すべてで価格の向きが正しいことを要求します。[SkinTools](WLMI/Recursion/SkinTools.lean) の `submit` と [OuterCandidate](WLMI/Trials/OuterCandidate.lean) がこれを得るための呼出しと乱数の費用をまとめます。

## 草稿の議論を確認する箇所

以下は証明の依存関係に沿って読むための対応表です。草稿の途中の定数や各補題の文をすべてそのまま定理にする代わりに、主定理に必要な性質を示しています。

| 議論 | 主なファイルと確認点 |
|---|---|
| 二色の表現と分割 | [SkinStart](WLMI/Pairs/SkinStart.lean) の初期因子、[Filtration](WLMI/Pairs/Filtration.lean) の小行列式、[Bonds](WLMI/Pairs/Bonds.lean) の履歴の持上げ、[BoardLift](WLMI/Pairs/BoardLift.lean) の狭い因子での復元 |
| 実重みの再帰 | [Scales](WLMI/Weights/Scales.lean)、[Quantile](WLMI/Weights/Quantile.lean) の残差と分位点、[Policy](WLMI/Weights/Policy.lean) の精度条件、[DenseCall](WLMI/Weights/DenseCall.lean)、[LocalTheorem](WLMI/Recursion/LocalTheorem.lean)、[LongSolve](WLMI/Recursion/LongSolve.lean) の規模別の再帰 |
| 価格付き探索 | [Seats](WLMI/Scaling/Seats.lean)、[WarmPass](WLMI/Scaling/WarmPass.lean) の桁の開始、[LayerPhase](WLMI/Scaling/LayerPhase.lean) の探索の進展、[RoundsCost](WLMI/Blocking/RoundsCost.lean) の調整回数と費用 |
| 補題 D | [SketchPool](WLMI/Distances/SketchPool.lean) の内積の非零探索、[HalfChoice](WLMI/Distances/HalfChoice.lean)、[HalfRenew](WLMI/Distances/HalfRenew.lean) の最小対と距離調整 |
| 補題 N | [SparseAmortize](WLMI/Delay/SparseAmortize.lean)、[SparsePhase](WLMI/Delay/SparsePhase.lean)、[RapidCycle](WLMI/Delay/RapidCycle.lean)、[RapidScale](WLMI/Delay/RapidScale.lean) の保留した更新と償却 |
| 組数が大きいときの探索 | [FlowLimit](WLMI/Flow/FlowLimit.lean)、[FlowTrace](WLMI/Flow/FlowTrace.lean) の未消費部分と先読み、[BandsDeck](WLMI/Blocking/BandsDeck.lean)、[EpochPhase](WLMI/Blocking/EpochPhase.lean)、[MenuAccount](WLMI/Blocking/MenuAccount.lean) の費用合算 |
| 最適性の検査 | [Repair](WLMI/Pairs/Repair.lean)、[RepairFactors](WLMI/Recursion/RepairFactors.lean)、[BorderOut](WLMI/Trials/BorderOut.lean) で価格を回収し、[Screen](WLMI/Trials/Screen.lean) で検査します。草稿の参考文献にある高速最短路定理を仮定しません。 |
| 停止性 | [SetupRun](WLMI/Language/SetupRun.lean)、[Clock](WLMI/Language/Clock.lean) と [InterpretTree](WLMI/Language/InterpretTree.lean) の全域的な実行規則、[Runtime](WLMI/Random/Runtime.lean) の試行上限、[Solver](WLMI/Fallback/Solver.lean) の増加路法の終了 |

## 行列積と掃き出しの費用

[Seed](WLMI/Algebra/Seed.lean) は整数係数をもつ有限の双線形公式の存在を使います。[Padding](WLMI/Algebra/Padding.lean)、[MatrixTheorem](WLMI/Algebra/MatrixTheorem.lean)、[Batch](WLMI/Algebra/Batch.lean) によって、整数係数を使う線形結合、零埋め、再帰、出力の取り出しを基本操作で実現します。[Sweep](WLMI/Algebra/Sweep.lean) と [FastGeneral](WLMI/Algebra/FastGeneral.lean) は順序付きの列選択を保つ消去とその費用を扱います。横長の分岐で使う貪欲な消去の例として、[Layout](WLMI/Reduction/Layout.lean) の `greedyCode` は長さ `d` のベクトル `h` 本に対して `600 (h+1)(d+1)²` 以下の費用を証明します。

草稿の補題 T に対応する [JointFast](WLMI/Tensors/ProductInterface.lean) は、正の `m,n,w` が `m,n ≤ 2^J`、`w^200 ≤ m^93`、`w² ≤ n` を満たす場合に使います。十分大きい `J` と長さパラメータ `l ≥ 2J` に対し、二方向の積をそれぞれ `J^D m n` 以内で行う構成です。ここでの `m,n,w` は個々の積の寸法です。補助的な標本集合が所要の相異性を満たす条件は、試行の正当性と成功確率の証明で処理します。

1. [CapsuleBound](WLMI/Circuits/CapsuleBound.lean) が小さい公式を構成できることを証明します。
2. [AuditValid](WLMI/Circuits/AuditValid.lean) と [SlotSeal](WLMI/Circuits/SlotSeal.lean) が各候補の係数の検査と選択を扱います。
3. [ArrayDot](WLMI/Products/ArrayDot.lean)、[AmplifiedMap](WLMI/Products/AmplifiedMap.lean)、[PoweredCorrect](WLMI/Products/PoweredCorrect.lean) が各層の実行、添字、転送、算術、結果復元を扱います。
4. [PriceScaling](WLMI/Products/PriceScaling.lean) と [SemiUniform](WLMI/Products/SemiUniform.lean) で計算量をまとめます。[StageGrant](WLMI/Generator/StageGrant.lean) の `catalog` が命令木の生成も含めて使える両方向の積を供給します。

## 出典と範囲

出発点はご提供の「任意体上の重み付き線形マトロイド交差に対する高速な強多項式アルゴリズム」研究草稿 3 です。証明は主定理から必要な構成を選び直しています。特に幅による分岐、価格証明書の回収、補助的な標本の生成、費用の定数が異なります。草稿中の数値検査や付属の Python スクリプトは Lean の証明に必要ありません。

* 草稿の文献 [8] は K. Matoya, [Deterministic Weighted Linear Matroid Intersection on a Word RAM](https://hexagonmath.org/2612.04348v1) です。そこで扱う固定有限体と整数重み向けの主定理は、ここでの主定理の仮定に含めていません。
* 草稿の文献 [9] は B. Tunc, [Optimal bilinear rank and fast circuits for thin matrix products](https://hexagonmath.org/pdf/2612.03138v1) です。
* 同梱した [OAI](OAI/) はテンソル指数に関する Lean ソースです。[出所](LICENSES/OAI-ORIGIN) と [Apache-2.0 ライセンス](LICENSES/OAI-Apache-2.0.txt) を同梱しています。`Integral.witness` を含むこれらの証明も一緒にビルドします。
