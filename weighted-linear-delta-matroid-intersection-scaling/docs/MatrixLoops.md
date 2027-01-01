# 行列演算のカウンタ実装と係数変換費用

[FastLDMI.MatrixLoops](../FastLDMI/MatrixLoops.lean) を読み込んでください。以下の定理の名前空間は `FastLDMI.Audit.MatrixLoops` です。元の実行定義は変更していません。

## 何を証明しているか

`kernels` は任意の正の ε に対し、体や入力寸法を選ぶ前に一組の行列演算プログラムを固定できることを示します。`Checked` の各節では、カウンタ実装の返り値と費用が元の実行関係を満たし、正当性と費用の上下界が同じ実行に対して成立します。既存の `MM.Realizes` の証明があれば、`checked` を直接適用できます。

| 節 | 計算 | 費用に含まれる項目 |
| --- | --- | --- |
| `product` | 各辺が正の上限 N 以下の長方形行列の積 | 使用するプログラムの選択、呼び出し、選ばれた係数表の変換 |
| `inverse` | 任意の長方形行列の一般化逆行列 | 再帰で呼ぶすべての正方積の係数変換 |
| `compact` | マスクで指定された主部分の正則性判定と主ピボット変換 | マスクの圧縮、圧縮後の掃き出し、復元に使う二回の積の選択と係数変換 |

後二者で体に対して要求する判定は `LDMI.ZeroOracle` の一引数零判定です。寸法ゼロも含みます。各辺の上限を満たすことや係数表が正しいことは、積の数学的な正当性や上界に使います。`multiply_exact`、`bank_exact` や `Panels.run_exact` の実行同士の一致にはこれらの条件は不要です。

## 単一要素の処理

[Counter](../FastLDMI/Audit/MatrixLoops/Counter.lean) の `down` では、残りの長さを検査し、一つ減らした値を次の添字とします。要素ごとに、検査、減算、要素の計算、単一セルへの書き込みまたはスカラー加算を行います。最後の検査にも一単位を使います。初期化の二単位は、カウンタの初期値と配列の確保または零の設定に使います。ループの実行に添字のリストは必要ありません。

* `store_exact` と `table_exact` は、最初にどんな値が残っていても全セルが書き換えられ、配列と時間が `MM.tabulate` と一致することを示します。初期化済みであることを表す `Option` は証明用です。
* `sum_exact` は `MM.addUp` と一致します。末尾から始め、各要素を累積値の左に加えるので、結合則を仮定せず元の括弧の順序を保ちます。

いずれも要素の計算時間は添字ごとに異なって構いません。[Product](../FastLDMI/Audit/MatrixLoops/Product.lean) は、`MM.Code` の配列構築、総和、定数表の各ループにこの実装を再帰的に適用します。[Generalized](../FastLDMI/Audit/MatrixLoops/Generalized.lean) と [Compact](../FastLDMI/Audit/MatrixLoops/Compact.lean) では、同じループと零判定を使って掃き出しとピボット変換を実行します。特に `generalized_exact` では、元の `MM.Schur.generalized` との一致を費用込みで示します。

## 入れ子の呼び出し

[Startup](../FastLDMI/Audit/MatrixLoops/Startup.lean) の `seed_bill` は、一回の積の費用を寸法の準備、[整数係数の体への変換](../FastLDMI/Audit/Coefficients.lean)、両入力の零詰め、再帰計算、出力の切り出しと固定の受け渡しに分解した等式です。係数は零と一から加減算で構成します。固定表を選ぶ存在証明と実行時の体への変換は区別します。

[Accounting](../FastLDMI/Audit/MatrixLoops/Accounting.lean) では、[元の費用漸化式](../FastLDMI/MM/RecCount.lean) の積の項から、再帰の深さ h に対する係数変換費用の倍率を $L(0)=0$、$L(h+1)=4L(h)+24$ として、対応する費用が実行時間に含まれることを示します。掃き出しの報告と非圧縮主ピボットにはさらに二回の積があります。圧縮した場合、[元のパイプライン](../FastLDMI/MM/Compressed.lean) は報告の後に二回の長方形積を呼び、同じ表を選んでもそれぞれ変換費用を支払います。`loads_formula` のべき乗は解析上の等式にのみ現れます。

[Panel](../FastLDMI/Audit/MatrixLoops/Panel.lean) の `Panels.run_paid` では、左入力を行ごとに分割する `TimeSplit.run` の各ブロックで費用を独立に数えます。行数を n、ブロックの高さを b とすれば回数は $\lfloor n/b\rfloor+1$ です。最後のブロックがすべて零でも省略しません。

スタックに保存した寸法や固定表の由来については [Field.md](Field.md) および [MatrixAudit](../FastLDMI/MatrixAudit.lean) も参照してください。ここでの精密化は行列ルーチンの入力配列が渡された時点からの実行を扱います。入力配列を準備する費用については、[呼び出し元の検証箇所](Metering.md) を参照してください。
