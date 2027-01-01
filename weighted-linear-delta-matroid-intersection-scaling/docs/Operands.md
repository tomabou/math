# Pulse の参照と実引数の検査

[Pulse.ref](../FastLDMI/Pulse/Core.lean) は既にある変数・スカラー定数・ハンドルを読む操作です。型だけを見ると `ref (f x)` も書けます。このため実際の呼び出し側で `f` が何を指し、いつその値が作られ、どの処理が利用時に走るかを検査します。

[FastLDMI.OperandChecks](../FastLDMI/OperandChecks.lean) は個別の実行に関する補助証明を集めます。[OperandAudit.lean](../OperandAudit.lean) はコンパイル前の Lean の項と補助定理の文を照合する独立の検査です。[主定理](../FastLDMI/Main.lean) の仮定には加えていません。

## 読み出しと実行を区別する箇所

| 原プログラム | 実際に行う操作 | 補助証明 |
| --- | --- | --- |
| [Spoke.project と access](../FastLDMI/Global/Spoke/Projection.lean) | セル内の `matrix` または `support` の手続き参照を取り出す。別の経路では `e`, `m`, セルを順に読み、`price` または `height` の一要素を読む | [Routine と Column](../FastLDMI/Audit/Operands/Project.lean) と [4 種類の実引数](../FastLDMI/Audit/Operands/Cells.lean)。一反復の本体は 5 または 17 操作。書き込み等を含む全体の時計は `4 + 9*v.len` または `4 + 21*a.len` |
| [visit](../FastLDMI/Global/Spoke/Visit.lean) と [enlist](../FastLDMI/Global/Spoke/Mark.lean) | 前の反復が返した値で手続きを呼ぶ。選択ビットが偽なら書き込み手続きを起動しない | [routed_engine と routed_writer](../FastLDMI/Audit/Operands/Activate.lean)。1 項の追加費用は呼出先の時間に 9 または 18 を加えた値。偽の枝は 7 |
| [Delivery.bucket](../FastLDMI/Global/Delivery/One.lean) の `t.order p` | [Press.ranking](../FastLDMI/Global/Press/Index.lean) が先に作った 2 列のハンドルを 1 ビットの添字で選ぶ。もう一つの生成元は [zeroStage](../FastLDMI/Global/Strip/Strand.lean) | [Orders.pair_paid, compiled, sentinel, use_bucket](../FastLDMI/Audit/Operands/Stage.lean)。2 回の表構築、選んだハンドル、後続の `prepare` と `scatter` の値と時間を接続 |
| [Local.body](../FastLDMI/TS2/Local/Body.lean) の `o.sheets m z` | [両モードのデスク](../FastLDMI/TS2/Rates/Family.lean) は [tune](../FastLDMI/TS2/Rates/Tuning.lean) を呼んで深さと間隔を計算する。行数 `16*m+8` はこの計算の途中で得る。参照取得では入力パネルをまだ処理しない | [Tuning.rows_paid, tune_paid, actual_desks, view_for](../FastLDMI/Audit/Operands/Tuning.lean) と [body_exact, charged, solve_exact](../FastLDMI/Audit/Operands/Invoke.lean)。寸法と実行手続きの参照処理は計 6 操作。`solve` が 6 回の成分取得と引き渡しに 18 操作を払い、呼出先の時間を全額加える。`dimensions` の数値上界には `0 < N` を使う |

`project` と `access` の実引数は [Spoke.issue](../FastLDMI/Global/Spoke/Assemble.lean)、[Spoke.physical](../FastLDMI/Global/Spoke/Probe.lean)、[Spoke.makeSlots](../FastLDMI/Global/Spoke/Projection.lean)、[Clay.consult](../FastLDMI/Global/Clay/Study.lean)、[Platter.seed](../FastLDMI/Platter/Initialize.lean) に現れます。これら 5 定義の 8 箇所で、渡す引数が対応するフィールド射影であることを検査します。

## 見かけ上の再計算を避ける箇所

[Boundaries](../FastLDMI/Audit/Operands/Boundaries.lean) には次の 3 件があります。

* `count_exact` は [Crown.count](../FastLDMI/Window/Crown/Count.lean) の初期表とカウント用の走査を同じ `bind` でつなぎます。元の時計はこの実行の時計に 5 を加えた値です。
* `copy_exact` は [Tier.Stream.copy](../FastLDMI/Tier/Stream/Number.lean) で使う長さを、[連続書き込み](../FastLDMI/Execution/Headers/Copy.lean) が最後に保持する添字に置き換えます。
* `falcon` は [Falcon.run](../FastLDMI/Falcon/Main.lean) の直前の [Heron.length](../FastLDMI/Heron/Fields.lean) が返す数で軸を作る形に書き換え、パルス全体の等しさを示します。

[Slate.hub](../FastLDMI/Global/Slate/Plan.lean) の `sons C m` も構文検査に出ます。これは [Strip.cable](../FastLDMI/Global/Strip/Strand.lean) を通じて解析用の残高関数に現れます。[ChoiceErase.arbitrary_accounts と program_direct](../FastLDMI/Audit/ChoiceErase/Reserve.lean) はこの関数を定数に置き換えても実行関係が変わらないことを保証します。実行する集合処理には [1 ビットずつの構築と読出し](../FastLDMI/Audit/Cells.lean) などの別の証明があります。

## 命令列を通じた手続きの呼び出し

[Pairing.convoy](../FastLDMI/Audit/Pair/Moves.lean) は、[Subcalls.convoy](../FastLDMI/Execution/Subcall/Moves.lean) の `trial`、`individual`、`low`、`advance` の四つについて、実引数に応じた計算を一回呼んだ記録と実行規則との同値性を証明します。命令列の費用はその計算の費用に呼び出しの一単位を加えたものです。

[Pairing.pivot_time](../FastLDMI/Audit/Pair/Method.lean) は、[Boundary.run](../FastLDMI/Execution/Boundary/Method.lean) のピボット変換を、軸の符号化、行列とマスクの格納、[カウンタによる圧縮ピボット](../FastLDMI/Audit/MatrixLoops/Compact.lean)、復元に展開します。零判定を指定すると同じ返り値が得られ、呼び出しの一単位を含めて時間が一致します。

## 検査の再現と範囲

`lake build +FastLDMI +FastLDMI.ProofChecks` の後、配布ディレクトリで実行します。

```sh
lake env lean -j1 -DautoImplicit=false OperandAudit.lean
```

[CostAudit](../CostAudit.lean) と同じ `Executes`、`Evaluates`、`Global.Program.Transcript.cost`、`Operates`、`operationCount`、`Instructions` から定義、非公開の値、帰納型のコンストラクタとその型をたどります。定理の証明本体はたどりません。この版で 15,817 宣言、11,541 個のデータ引数を検査し、`Pulse.ref` の直接適用 2,796 箇所と部分適用 94 箇所を見ています。引数の形に応じた共通規則に加え、個別の 291 件を出現回数込みで照合します。7 個の小さい検査例と、対応する補助定理 19 件の文も検査します。

* `skeleton` は局所定義をたどり、レコード生成の中身、射影対象の計算、関数値を返すフィールドへの追加引数を記録します。`_` は局所値や定数およびその単純な組み立てと射影を表します。`apply#` の数は束縛変数の位置です。
* `links` は参照の実引数と生成元の 13 箇所を照合します。`bound:` は、直前までのモナド計算から渡された値の発行元を表します。`handoffs` には `Pulse.invoke` 経由の呼び出し 80 箇所があります。
* 構文照合が認識するのは明示した操作、局所束縛と実引数の形です。すべての高階関数の意味、全ての暗黙引数、任意に変更した実装の計算量を機械的に判定するものではありません。登録済み関数の実装を変更した場合も、対応する実行補題とその適用条件の確認が必要です。手続き呼出しが有限の実行を選ぶ条件は [GuardAudit](GuardAudit.md) にまとめています。
