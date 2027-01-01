# 検証済みの行列演算

`FastLDMI.MM.Main` の主定理は `FastLDMI.MM.matrix_kernels` である。任意の
正の ε に対して、入力長と体に依存しない有限の整数表を持つ `Kernels`
とその `Realizes` 証明を与える。

| 使用箇所 | 定理 | 証明する内容 |
|---|---|---|
| 行列積 | `rectangular_program` | 形状ごとの決定的な積と実行時間 |
| 正方積 | `Realizes.wide` | 指数 9/4 + ε |
| 細長い積 | `Realizes.thin` | 形状 (1, 1, 1/2) で指数 2 + ε |
| 掃き出し | `Realizes.report` | 一般逆行列、行・列基底、全ての先頭部分の階数、指数 9/4 + ε |
| 主ピボット変換 | `Realizes.pivot` | マスクの圧縮、特異性判定、座標交換、B14 の二つの上界 |

`Code.lean` の帰納的な構文と `Code.run` が基本演算を定める。入力を表す
配列と入れ子配列の各行は参照として扱う。配列構築、添字計算、総和、切り出し、
零詰め、定数表の用意も計上する。定数表の整数は体の零と一から作る。
`Operation.lean` はこの言語に零判定や除算などを追加する。
`Tasks.lean` などの実行関係は、値と時間の対を返す一回の評価との等式である。

有限の整数表の存在証明には OpenAI の `Integral.witness` を用いた。
Matoya の公開リポジトリに収録された版を Lean 4.28 に移植した。
依存元と変更箇所は `LICENSES/OAI-ORIGIN` に記載した。
係数表を実行する再帰、積の正当性、実行コスト、掃き出しと
ピボット変換はこのディレクトリで証明している。

```sh
lake build FastLDMI.MM.Main
```

```lean
import FastLDMI.MM.Main
#print axioms FastLDMI.MM.matrix_kernels
#print axioms FastLDMI.MM.Realizes.report
#print axioms FastLDMI.MM.Realizes.pivot
```
