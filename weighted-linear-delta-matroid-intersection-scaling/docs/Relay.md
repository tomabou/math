# 移動に使う三つの列の作成

[RelayAudit](../FastLDMI/RelayAudit.lean) から読み込めます。名前空間は `FastLDMI.Gliding.Columns` です。[元の選択手続き](../FastLDMI/Window/Relay/Choose.lean) は、各添字に対する代表、種類、体上の係数を三つの列として返します。代表と種類の二つの列に対する線形項 $38n$ を、別々の走査に展開しています。$n$ は渡された軸の長さです。

| 処理 | 証明した費用 |
| --- | --- |
| [代表を読む](../FastLDMI/Execution/Relay/At.lean) | 1セルにつき11。ハブ、所有者、候補のタグと値を読み、直和の添字を外します。 |
| [種類を読む](../FastLDMI/Execution/Relay/At.lean) | 1セルにつき13。所有者を求めた後で種類と印を読み、印により返す値を選びます。 |
| [各列を順に作る](../FastLDMI/Execution/Relay/Array.lean) | 1列につき、終了時の4と各セルの7に、そのセルの計算を加えます。 |
| [二つの走査を合計する](../FastLDMI/Execution/Relay/Pass.lean) | $8+((7+11)+(7+13))n=8+38n$ です。 |
| [引数と返り値を渡す](../FastLDMI/Execution/Relay/Choose.lean) | 3列の呼び出しと受け渡しに10を加えます。元の固定費用18は、終了時の8とこの10です。 |

`written_both` は、入力に含まれるすべての添字について、二つの配列のそれぞれに一度ずつ書き込みがあることを証明します。空の軸でも初期値の読み出しはありません。`pass_get` は書き込んだ値を読み出せることを示します。

残る係数列は元の計時付き配列構築 `Index.fill` で作ります。各セルでは実際の種類を調べて、必要な場合だけ [方向を計測](../FastLDMI/Execution/Relay/Quotient.lean) します。分母の零判定が真なら零を読み、偽なら除算を行います。入力を得る [二つの照会](../FastLDMI/Execution/Relay/Consult.lean) も個別に計上しています。

`choose_eq` は三つの列を返す処理について、`pick_eq` はさらに [走査手続きに組み込んだ処理](../FastLDMI/Execution/Relay/Pick.lean) について、元の結果と費用の対との等式です。いずれも任意の正しい零判定で成り立ちます。
