# Small exact examples / 小規模な検算

The Python code follows the mathematical search in Sections 3–7 of the [paper](../paper/main.pdf). It uses prime fields, integer costs, arbitrary-precision auxiliary integers and direct matrix operations. The optimized stream, buffer and word data structures of Sections 8–9 are outside its scope. The code is for inspecting the proof. It is independent of the two verified Lean programs.

[日本語の説明](#日本語)

## Reproduce the examples

Use Python 3.10 or later with assertions enabled. Only the standard library is needed. Run these commands from this directory.

```sh
python3 parity.py
python3 check.py --trials 1500
python3 check.py --trials 16000 --seed 623721 --binary4
python3 minors.py
```

In [parity.py](parity.py), `solve(matrix, costs, prime)` expects a full-row-rank matrix over the prime field. Each pair consists of adjacent columns. Pair $i$ has columns $2i$ and $2i+1$. The modulus must be prime and costs must be signed integers. Rank and primality are input promises. The return value is a zero-based list of pairs, or `None` for infeasibility. An empty matrix returns `[]`.

```python
from parity import solve

matrix = [
    [1,0,1,0,0,0,0,0],
    [0,1,0,0,0,0,1,0],
    [0,0,0,1,1,0,0,0],
    [0,0,0,0,0,1,0,1],
]
assert solve(matrix, [-5,-4,4,1], 3) == [1, 3]
assert solve([[1,1,0,0], [0,0,1,1]], [0,0], 2) is None
```

The two `augment` events in the first example have primary clock values $-5/2$ and $1$, relative to the initial root price. The selections are first $A$ and then $B,D$, with final cost $-3$. The history stores doubled times. The script displays them divided by two. Events can have identical primary time and distinct auxiliary labels. Read the selected set at `augment` events, when the entire change has completed.

| Sections | Methods of `Search` |
|---|---|
| 3–4 | `__init__`, `pivot`, `refresh`, `check` and the separate class `Ring` |
| 5 | `contacts`, `sweep`, `tick`, `collide`, `fold` |
| 6 | `release`, including the `cancellation` and `refold` events |
| 7 | `prepare_children`, `prepare`, `augment`, `cleanup` |

The code pivots on the unique matching at the top. The order of those pivots is immaterial. An additional tight correction to another matched entry would require an alternating four-cycle, and a Schur update preserves uniqueness of the remaining matching. The paper uses the simpler degree-one order to count the work.

## What the tests cover

[check.py](check.py) computes ranks independently by elimination and enumerates every subset of the required number of pairs. It orders ties by the bit mask of the subset, consistently with the auxiliary labels. The two commands above check 17,500 seeded inputs. The optional `--binary4` mode also enumerates all 20,160 invertible binary $4\times4$ matrices, with cost vectors $(0,0),(-1,3),(3,-1)$. These 60,480 runs are useful for changes inside the search, including cancellations. For an invertible square input the final basis itself is forced. The rectangular tests include competing bases and infeasible cases.

[minors.py](minors.py) is a separate test of (3.2). At each refreshed matrix state in four examples, it tries **every** $m$-element subset of the remaining real columns, including subsets that split pairs. Other cardinalities cannot pass the test since a balanced dummy set and a basis of size $m$ leave unequal side counts in the minor. It compares the rank of the chosen columns with nonsingularity of the full alternating exchange minor.

| Instance | Inspected states | Minor tests | Expected output |
|---|---:|---:|---|
| Four pairs in Section 2 | 3 | 3,316 | `[1, 3]` |
| Cancellation in characteristic two | 5 | 1,480 | `[0, 1]` |
| Forked ring becoming simple | 7 | 7,320 | `[1, 3]` |
| No paired basis | 4 | 99 | `None` |

These are finite checks of the examples and the implementation. The general proof is in the paper.

## 日本語

[日本語論文](../paper/main-ja.pdf)の第3–7節に従って、小さな例を素体上で計算する。Python 3.10 以降の標準ライブラリだけを使う。上のコマンドはこのディレクトリで、アサーションが有効な状態で実行する。入力は行フルランクとし、素数を法として指定する。費用は整数で、隣り合う二列を一組にする。出力は0から始まるペアの番号のリストで、解がない場合は `None` になる。

`parity.py` の `augment` 行を追うと、最初の増大で $A$ を選び、次の増大で $B,D$ に取り替える様子が分かる。時刻は初期の根の価格を基準とする主成分を表示する。`check.py` では必要な個数のペアを全列挙して独立性と最適値を照合する。二つの乱数系列で計17,500件、さらに二元体上の可逆な4次正方行列すべてに三つの重みを付けて計60,480件を調べられる。正方行列の場合は最終解が決まっているが、途中での成分の相殺も検査できる。

`minors.py` は4例について、途中の各状態でペアを分割する候補も含めて実点から $m$ 列を選ぶすべての選択を調べ、式 (3.2) の左右を比較する。全19状態、12,215回の小行列の判定を行う。この参照実装では任意精度整数と直接走査を用いる。第8–9節の高速化や Lean で検証した機械の実行時間を測るベンチマークではない。
