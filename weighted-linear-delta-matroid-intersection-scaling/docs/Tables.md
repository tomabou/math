# 主定理のアルゴリズムが使う行列演算

[主定理](../FastLDMI/Main.lean) と [展開した定理](../FastLDMI/Statement.lean) では、アルゴリズム $a$ を選ぶ際に `CheckedTables.Installed a.val` を証明します。$a$ は有限なパラメータと適格性の証明の対で、`a.val` は [パラメータ](../FastLDMI/Global/Concrete/Parameters.lean) そのものです。この証明は体、寸法、入力の量化より外側にあります。

## どの表に関する証明か

[Installed](../FastLDMI/Execution/Tables/Install.lean) は、固定したパラメータ $x$ の中にある四つの部分について次を要求します。

| データ | 主に用いる計算 | 定理の内容 |
| --- | --- | --- |
| `x.kernels` | 全体の行列演算 | [Family](../FastLDMI/Execution/Tables/Core.lean) が正方積、細長い積、幅ごとに選択する積、一般逆行列、主ピボット変換を保証 |
| `x.menu` | 二つの短辺が等しい積 | [Grid](../FastLDMI/Execution/Tables/Grid.lean) がべきの比較による選択、参照、呼び出し、係数変換を含む費用と積を保証 |
| `x.ordinary` | 通常の探索 | [Search](../FastLDMI/Execution/Tables/Search.lean) が両方の探索の基本演算、各段の二つの表、追加の長方形積を保証 |
| `x.tied` | 重み付き再帰 | `Family` をこの別のパラメータにも適用 |

`Family` は `Rectangular` と [MatrixLoops.Checked](../FastLDMI/MatrixLoops.lean) を含みます。通常の探索で使う `Package` は基本演算の `Family` に加えて、表中のすべての適格な添字について [Tile](../FastLDMI/Execution/Tables/Tile.lean) の対を持ちます。各表の添字、行数、列数、内側の幅、時間の指数がこれらの命題の引数です。これらの局所解析の定数には演算ごとの差を許し、全実行で共通の定数 $C$ は外側で別に選びます。

## 単一の積を追う

[カウンタ実装](../FastLDMI/Audit/MatrixLoops/Product.lean) の `multiply s N X Y` は、係数表 $s$ と寸法の上限 $N$ を使い、再帰の深さと寸法列を計算してから乗算コードを実行します。正しい寸法の仮定の下で、`Rectangular` と `Tile` は同じ結果 $v$ について以下を同時に示します。

* $v$ は元の `s.run N X Y` と、返り値および費用の両方を含めて等しい。
* `Matrix.of v.value = X * Y` が成り立つ。
* [整数係数の変換費用](../FastLDMI/Audit/MatrixLoops/Startup.lean) `fee s.tables` は `v.cost` より小さい。
* `v.cost` は対象の形状に応じた上界以下である。

幅を選ぶ `Grid` は、選択後の表に対して同じ変換費用を使います。該当する積では、選択の時間とその表の変換費用にさらに10を加えた数が、実行時間より小さいことまで証明しています。[行列演算のループ](MatrixLoops.md) に消去とピボット変換での変換回数があります。

## 実行費用との接続

1. [regular と with_tables](../FastLDMI/Execution/Tables/Supply.lean) が、二種類の通常探索の構成時に実際の表に関する証明を保持します。
2. [scheme と installed](../FastLDMI/Execution/Tables/Install.lean) が同じ設定について、全体・再帰・幅の異なる積も合わせて確認します。数値上界と解析証明は実行時のデータに含まれません。
3. 同ファイルの `choose` が、[具体化](../FastLDMI/Audit/UniformCost/Universal.lean) したプログラムの計時付き正当性と `Installed` を同一のパラメータで結びます。
4. [transfer](../FastLDMI/Execution/Tables/Transfer.lean) はそのままの $a,C$ を使い、入力から返り値までの [実行記録](Execution.md)、[命令列](Listing.md)、総費用上界を復元します。
