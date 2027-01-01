# 主定理の実行記録と停止性

[FastLDMI.Main](../FastLDMI/Main.lean) をインポートすると、入力型、固定プログラム、実行規則、主定理 `FastLDMI.weighted_linear_delta_matroid_intersection` が使えます。以下では `FastLDMI` を省略します。

## 返り値と費用はどう決まるか

[Evaluates a test J s r](../FastLDMI/Execution/Full/Record.lean) は、アルゴリズム、零判定の正しさ、入力、出力と有限の実行記録との関係です。[Program.executes](../FastLDMI/Audit/CallTree/Physical.lean) が与える二つの条件から成ります。

```lean
P.routed test J s r.calls ∧ CallTree.Sequence (parts r.calls) r.events
```

* [routed](../FastLDMI/Audit/CallTree/Boundary.lean) は入力から出力までの制御と実際の引数、途中の返答を含む呼び出し順を定めます。
* [Sequence](../FastLDMI/Audit/CallTree/Fragment.lean) は各呼び出しの命令を実行し、展開した操作列を定めます。実行を認める条件に最適性や時間上界は含まれません。

[operations](../FastLDMI/Execution/Full/Record.lean) は寸法と制御値を計算した初期設定の列に、本体の展開後の列を連結したものです。`r.cost` はこの一つの列に対する `CallTree.duration` です。[費用の等式](../FastLDMI/Audit/CallTree/Ledger.lean) によって列の各項は次のいずれか一つに分類されます。

| 種類 | 加える費用 |
| --- | --- |
| 帰着、桁処理、数値制御の基本操作 | 一操作につき一単位 |
| 局所計算 `calc p` | `p` の計時付き再帰が返した時間 |
| 手続き `task op x e` | 入力 `x` に対する `op` の実行証明 `e` に伴う時間 |

呼び出しを展開した箇所で展開前の時計を重ねて足すことはありません。[Accounted](../FastLDMI/Execution/Full/Bill.lean) はこれらの費用の和が二種類の実行の時計と一致すること、および [実際の計算と呼び出しの出所](../FastLDMI/Audit/CallTree/Itemized.lean) を保証します。複合手続きの内部は [基本操作ごとの費用の証明](Metering.md) に従います。実行記録は証明用の観測結果です。プログラムが記録を書き出す費用は要求しません。

## 実行順と呼び出し先の決定

[Console.Executes](../FastLDMI/Execution/Console/Execution.lean) は、入力と要求のタグから定まるルーチンを使って、返り値と発行した各命令の実引数を求めます。[全体の決定性](../FastLDMI/Execution/Console/Native.lean) は、返り値とこの命令列の両方の一意性です。主定理の [Console.Detailed](../FastLDMI/Execution/Console/Detail.lean) は計時付き実行との同値と[整数での帰着の記録](MatoyaReplay.md) も含みます。[ルーチンの読み方](Console.md) に実行規則と全種類の要求の対応表があります。

## 主定理で実行できる命令の列

[Wires.Driven](../FastLDMI/Execution/Wires/Public.lean) は [Locals](Locals.md) の有限構文と [Wires](Wires.md) の手続きを組み合わせます。元の `OperandRun` からこの形の実行を得ることができ、逆にこの形の実行からも各命令の費用を変えずに `OperandRun` を復元できます。上位の記録とこの実行の命令列を固定すると、[各上位操作の区間は一意](../FastLDMI/Execution/Wires/Unique.lean) です。

## 局所処理の展開

`Accounted.expansion` は全26種類の局所計算をさらに[高水準の命令列に展開](Boundary.md)します。各命令は基本操作、引数を指定した下位手続き、実行証明付きのサービスのいずれかです。[Invoice](../FastLDMI/Execution/Boundary/Certificate.lean) は元の操作と展開後の区間で結果と費用が一致することを示します。[Funded](../FastLDMI/Execution/Boundary/Funded.lean) は各命令に正の費用が含まれることを保証します。

さらに主定理の `Detailed` と [Instructions](../FastLDMI/Execution/Subcall/Operational.lean) は、手続き本体を含む[命令列](Subcalls.md)を与えます。この段階で各項は一つの基本命令または時間モナド計算になります。各項の費用は正で、列が長さ $d$ なら $d\le r.\mathrm{cost}$ です。ここでも合計額は元の実行と一致します。

## 手続き呼び出しの前後

[Framed](../FastLDMI/Execution/Frame/Grammar.lean) は操作列を二種類のまとまりに分割します。一つ目は正の費用を持つ単独の操作で、手続き呼び出しはここに含められません。二つ目は次の四項がこの順に並ぶ区間です。

1. 入力を準備する局所計算 `q` が少なくとも4単位を使います。
2. 呼び出し先へ移る1単位を使います。
3. 準備した値 `q.val` を引数とする実行の費用を加えます。
4. 呼び出し元へ戻る1単位を使います。

[Plan.frame](../FastLDMI/Execution/Frame/Plan.lean) は選ばれた分岐をたどり、[command_funded](../FastLDMI/Execution/Frame/Bank.lean) は個々の命令で引数をどう組み立てるかを照合します。[Program.framed](../FastLDMI/Execution/Frame/Program.lean) が全体に適用します。

操作列の長さを $L$、呼び出しの回数を $k$、各手続き本体の費用の総和を $B$ とすると、`Accounted.paid` は $L+2k+B\le r.\mathrm{cost}$ を保証します。各呼び出しに四項を使い、準備と制御の費用だけで少なくとも六単位になるためです。さらに [11種類の手続き](../FastLDMI/Audit/ServiceTime/Cases.lean) の具体的な先頭処理から、それぞれの実行費用が正であることを示しています。[インストールされた手続きの証明](../FastLDMI/Audit/ServiceTime/Installed.lean) と [記録中の実行との対応](../FastLDMI/ServiceTime.lean) によって $k\le B$ となります。[個々の操作の正値性](../FastLDMI/Execution/Frame/Positive.lean) を使い、`Accounted.each` はすべての項に正の費用があることを、`Accounted.length` は $L+3k\le r.\mathrm{cost}$ を保証します。これらは実行費用の定義を変えずに導いた下界です。

## 展開後の整数と添字

[Operational.surface](../FastLDMI/Execution/Full/Surface.lean) は、展開後の操作列から取り出した帰着と桁処理の全命令が、制御部の命令と同じ順に現れることを示します。ここで各桁の手続き呼び出しを、返り値の構成に使われた [二つの読み出しと二つの書き込み](../FastLDMI/Execution/Surface/Return.lean) で置き換えます。これ以外の帰着や桁処理の命令が呼び出し内で追加されることはありません。

[範囲の移送](../FastLDMI/Execution/Surface/Limits.lean) により、`Accounted.digit` は `r.operations` にあるすべての `Piece.digit` の整数オペランド、算術結果、添字と表の長さに [命令別の制約](../FastLDMI/Execution/ScalarBound/Limits.lean) を与えます。`Accounted.exactHalf` は同じ列で桁の位置を二等分するすべての値が正の偶数だと保証します。手続き内部で別に行う偶奇判定の整数商については [Parity.md](Parity.md) を参照してください。

## 制御部への射影

[Operational.erase](../FastLDMI/Audit/CallTree/Operational.lean) で呼び出しの内訳を忘れると、[制御部の定理](../FastLDMI/Complete.lean) における一意の `RunLog` が得られます。逆に `compiled_detailed` が同じ入出力と時計を保つ詳細記録を一意に復元します。

`Runs a test J s l` の引数はアルゴリズム、零判定の正しさ、入力、出力、実行記録です。[Operational.run](../FastLDMI/Execution/Operational.lean) の定義の本体は次の通りです。

```lean
letI := test.equality
let a := install P K n x y
l.setup = a.events ∧ Whole.outer a.pages J s l.tape
```

`P` はアルゴリズムをコンパイルしたプログラムです。`install` が寸法とスケジュールを実際に計算し、その返り値を使って本体を構成します。同じ `Whole.outer` の導出から、出力 `s` と本体の記録 `l.tape` を得ます。この規則には解の最適性、入力の歪対称性、費用上界の条件がありません。

* [準備](../FastLDMI/Execution/Number/Physical.lean) で実行した各基本操作は一単位です。[Runs.setup](../FastLDMI/Execution/Observation.lean) は寸法計算、二つの読み出し、制御移動、制御値の計算、本体への移動の順に列を展開します。
* [本体の記録](../FastLDMI/Audit/Whole/Tape.lean) には帰着の基本操作とスケーリングの各ステップが並びます。帰着の前後処理で呼び出しを包む `join` は、受け渡しの七操作も記録します。`join_time` は前処理、呼び出し、後処理の費用にちょうど七を加える式です。
* スケーリングの基本操作は一単位です。初回と各桁の手続き呼び出しには [入力、出力、経過時間と、その実行の証明](../FastLDMI/Audit/DigitSteps/Script.lean) を保持します。[接続の証明](../FastLDMI/Audit/Whole/Equivalence.lean) で、各手続きの実行結果を次の処理に渡します。

`l.cost` は初期化列の長さと本体の各項の費用の総和です。実行記録は検証用で、その書き出しをアルゴリズムに要求しません。記録には複合手続きの呼び出し単位での項もあります。内部の再帰や走査の費用は [各手続きの定義と証明](Metering.md) に従います。辞書の償却計上では [未使用分も含めて実費を覆うこと](Directory.md) を別途示しています。

## 証明の接続

[CheckedTables.transfer](../FastLDMI/Execution/Tables/Transfer.lean) が、下の2から7までの接続を行います。

1. [CheckedTables.choose](../FastLDMI/Execution/Tables/Install.lean) が [行列演算の証明付きの設定](Tables.md) と正の定数を選び、[UniformCost.Fixed](../FastLDMI/Audit/UniformCost/Envelope.lean) を同時に得ます。これは [整数重み付きの計時付き定理](../FastLDMI/Algorithm.lean) と同じ実行関係です。選ぶプログラムと定数は体や入力に依存しません。
2. [Operational.physical_iff](../FastLDMI/Execution/Projection.lean) は、任意の答え $s$ と任意の自然数 $t$ について、計時付き実行があることと、答えが $s$ で費用が $t$ の記録を伴う実行があることの同値性を証明します。これを存在方向に使って有限実行を得るので、停止性を仮定する必要がありません。
3. 同じファイルの `Operational.single` は、固定された手続きの決定性から出力と記録の両方の一意性を導きます。時間が等しい場合に異なる記録が許される余地も除きます。
4. 逆方向の含意を任意の実行に適用し、その出力の `IntegerSpec` と、その記録の費用上界を一緒に得ます。
5. [Operational.transfer](../FastLDMI/Execution/Full/Transfer.lean) が初期設定とすべての桁の呼び出しを含む記録を展開します。主定理は `Runs.safe` も用いて、展開した実行についての一意性、費用等式、整数演算の不変条件と計算量を同時に得ます。
6. [Subcalls.recorded](../FastLDMI/Execution/Subcall/Transfer.lean) が実行記録を保持したまま、手続きの命令列の存在、各項の正値性、合計の一致を結論に加えます。
7. [Listing.recorded](../FastLDMI/Execution/Listing/Transfer.lean) が [各命令の引数と呼び先を指定する形式](Listing.md) でも、まったく同じ出力と費用の対が得られることを証明します。

## 実行上の不変条件

[FastLDMI.RunProperties](../FastLDMI/RunProperties.lean) と [FastLDMI.ScalarAudit](../FastLDMI/ScalarAudit.lean) をインポートすると、同じ `Runs` について次の検査ができます。

| 補題 | 実行に対して成り立つこと |
| --- | --- |
| [Runs.invoice](../FastLDMI/Execution/Signed.lean) | 総費用は初期設定、帰着の基本操作、スケーリングの基本操作、初回計算一回、各桁の手続きの費用に分解される。 |
| [Runs.order](../FastLDMI/Execution/Observation.lean) | 初回の後、正の二冪の二等分と桁の処理が対で交互に現れる。対の個数は [horizon](../FastLDMI/ScalingDigits.lean) 以下。 |
| [Runs.exact_division](../FastLDMI/Execution/Signed.lean) | 実行中の `half b` は常に $b>0$ かつ $b=b/2+b/2$ を満たす。 |
| [Runs.operands](../FastLDMI/ScalarAudit.lean) | 各符号付き演算の引数と結果を [permits](../FastLDMI/Execution/ScalarBound/Limits.lean) で検査し、各配列の読み書きやループの終了位置も確認する。 |
| [Runs.signed_bound](../FastLDMI/ScalarAudit.lean) | 符号付き制御部と各桁の手続きに渡す重みなどの絶対値は $2^{19}(64\cdot421N)^3(W+1)$ 以下。 |

この整数範囲の主張はスケーリング制御部に関するものです。体の元の表現に対する語長制限は設けていません。


[呼出し単位での分解](Roster.md) では元の記録と同じ順序で、各要求から制御と計算に何単位ずつ費やしたかを読み取れます。桁処理の各コマンド前後の値については、[森の価格と双対変数の履歴](PriceHistory.md) を参照してください。

[キャッシュを使う命令](Stored.md) については、同じ入力に対する有限な記録の存在と、実際に発行された命令の一つずつに対する費用の一致を示します。[命令間での引き継ぎ](Carry.md) と [表の列数](FiniteCargo.md) を組み合わせ、実行の途中で任意の手続きが渡されることを排除します。

[価格の範囲](MassBounds.md)では、コマンドの履歴と実際の総費用を結び付けます。[主定理に接続する補題](../FastLDMI/Audit/Mass/Public.lean) の `fixed_by_time` は、その履歴の変化量を用いた途中の評価から、どの同一寸法、同一最大絶対重みの入力にも適用できる絶対値の上限を導きます。

[料金の細分化](Movement.md) は、[実際の手続き](../FastLDMI/Movement/Chosen.lean)に固定した時点で結果を受け渡す命令を観測し、元の計時付き実行と同じ制御、返り値の型と値を保つことを示します。各命令が正の時間を持ち、合計が元の実行を超えないことも同じ記録について成り立ちます。

## 検索の準備と解決を展開した実行

[ServiceSteps](ServiceSteps.md) は、初期設定と検索の反復の順序を確かめてから、各回の[準備と解決](Demand.md)を内側の命令に展開します。[実行の照合](../FastLDMI/ServiceSteps/Integrated.lean)で、応答と料金を各位置で比較し、展開後の料金と未使用分の総和が元の実行費用になることを証明します。[主定理](../FastLDMI/Main.lean)の同じ定数がこの操作列に適用されます。

## 平坦な命令列に対する上界

[ServiceFees](ServiceFees.md) は、命令を基本操作と実引数を持つ呼び出しに分け、各呼び出しが返す費用の合計に基本操作の個数を足すと実行費用になることを示します。[unit_cost_D25W](../FastLDMI/Statement.lean) がその上界と、任意の真部分列の費用が厳密に小さいことを与えます。
