# Observing the adaptive cutoff

In the `graphic-matroid-parity` directory after `lake build GMP`, run

```sh
lake env lean --run examples/Simplified.lean --compare
lake env lean --run examples/Simplified.lean --adaptive 6 0 1 1 2 2 1 1 0 1 2 0 1
lake env lean --run examples/Simplified.lean --adaptive --events 0
lake env python3 -B examples/compare_simplified.py --compare
```

Each input starts with the vertex count `N`, followed by four zero-based endpoints `u v x y` for every pair of undirected edges. For batch use, supply `--batch FILE` in place of the numbers, with one space-separated input per line. Invalid rows print `invalid`. Omitting both the numbers and `--batch` runs the built-in examples.

The default command calls [`Compact.probe 8`](../GMP/Compact/Program.lean). The flag `--adaptive` calls [`Adaptive.probe 8`](../GMP/Adaptive/Program.lean). With `--compare` the fixed result appears on the left, the adaptive result on the right. Each side gives the mask in original pair order, the outcome and the length of the chronological scalar event list. An `optimal` line includes restoration of every output bit. A `continue` line stops just before the general call on the reduced graph, so only the executed prefix is charged. The dash denotes an unavailable mask or a mask of length zero. The CLI does not run the general continuation. The empty input with `--adaptive --events 0` begins with `- optimal 137` and then prints the 137 operations.

## A change at the boundary

The last example of `--compare` has five vertices and ten different usable pairs. Try the same line separately.

```sh
lake env lean --run examples/Simplified.lean --compare 5 \
  0 4 1 4  0 1 0 2  1 3 3 4  0 1 0 4  0 1 1 2 \
  0 1 1 4  0 1 2 4  0 2 0 4  0 2 1 2  1 2 2 4
```

```text
- continue 11602 | 0110000000 optimal 771427
```

A greedy scan starting from either end gets stuck after one pair. The pairs at positions 1 and 2 form a tree with edges $01,02,13,34$, reaching the bound of two pairs on five vertices. The adaptive program can certify this optimum here by trying all $2^{10}$ trial masks. In trial $j$, bit $i$ requests pair $i$ in increasing label order. A request is accepted if it preserves the forest. The first trial to accept two pairs is $j=6$, and ties preserve that winner. The cost on the right includes those trials. The cost on the left ends before a solution has been returned.

| Charged work | Fixed | Adaptive |
| --- | ---: | ---: |
| Simplification, dispatch and any restoration | 6,486 | 6,792 |
| Additional volume test | 0 | 25 |
| Reverse greedy and size test | 1,193 | 1,193 |
| Reverse spanning test | 1,941 | 1,941 |
| Forward spanning test | 1,943 | 1,943 |
| Final cutoff and any trials | 39 | 759,533 |
| Total | 11,602 | 771,427 |

Across all 1,024 trial masks, 1,271 accepted requests and 9,317 traversals of strict parent links contribute to [the enumeration price](../GMP/Enumerate/Exact.lean). The last row of work on the right thus costs $13+7\cdot10+1024(17+10\cdot5+57\cdot10)+33\cdot1271+7\cdot9317$.

Write $M$ for the original pair count and $k$ for the count after simplification. Set $d=\max(k-8,0)$. The [volume test](../GMP/Adaptive/Test.lean) divides $N+M+1$ by four exactly $d$ times. A positive quotient enables enumeration if the first three tests have failed. The guarantee applies whenever $4^d\le N+M+1$. The example has equality $4^2=16$. Isolated vertices and duplicate pairs still contribute to the original volume. Whenever the test admits enumeration, $2^k\le 256\sqrt{N+M+1}$. The trial counter is bounded by that number and the reduced graph has at most $4k$ active vertices. The certified cost on this region is linear in $N+M+1$ for the fixed base cutoff.

The Python check also keeps an eleven-pair reduced graph fixed and increases the original volume from 63 to 64 by adding one isolated vertex or one duplicate pair.

## What the trace certifies

`--events` prints one letter per charged operation in order. These letters identify operation classes and omit operand values. The alphabet is `A` arithmetic, `C` comparison, `F` field operation, `Z` zero test, `B` Boolean logic, `L` load, `S` store, `X` assignment and `G` guard. Parsing, formatting and the reference implementation's wall time lie outside this model.

[Adaptive.certificate and Adaptive.complete](../GMP/Adaptive/Success.lean) prove maximum cardinality and the full scalar execution on a hit. [Trace.probe_splice and Trace.execution_splice](../GMP/Adaptive/Trace.lean) compare with a fixed program whose cutoff is $k$ when the volume test passes and eight otherwise. After simplification and the first assignment, exactly one new block is inserted.

```text
LXAXAX LXAXAX (GAXA repeated d times) GXCXG
```

All other events agree, including any later continuation. This adds $4d+17$ operations relative to the **chosen** cutoff. The two displayed CLI columns use a fixed cutoff of eight and a dynamic cutoff. [CLI.comparison](../Tests/AdaptiveCLI.lean) proves that each valid input has one of two outcomes. Either both results agree with exactly this block inserted in the trace, or an earlier continuation becomes a certified optimum. The totals can differ by much more in the second case.

The [independent regression](../examples/compare_simplified.py) uses integer bit length to decide admission. It checks the original masks by graph search, recomputes each scalar event and compares both traces in order. Add `--extended` for the larger test families.
