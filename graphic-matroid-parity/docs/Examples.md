# Reproducing the examples

Use [the executable first branch](Screen.md) to inspect a complete scalar execution on an input where the early stopping test succeeds. The examples below use an independent exact method suitable for small graphs, including those on which the stopping test fails.

## A separate exact calculation

Run these commands from a built checkout. [`Paper.lean`](../examples/Paper.lean) prints three selections for the examples in the first, second and fourth rows below. Each line beginning with “Charged operations” measures a separate run on the original input. The displayed charges use the fixed-record convention of the subroutine proofs. The [cost model](Model.md) explains how to count the fields separately. The greedy pass here takes the original labels in increasing order. In [Algorithm 1](Screen.md) the first scan takes them in decreasing order. The increasing scan after a miss uses the survivors only.

```sh
lake env lean --run examples/Paper.lean
lake env lean --run examples/Paper.lean 5 0 1 2 3 0 2 1 2 2 4 3 4
```

The second command runs the example with two blossoms in the paper. The first integer is the number of vertices. Each group $u,v,x,y$ gives the pair of edges $uv,xy$. Labels start at zero. For brevity the table uses a string of zeros and ones in label order.

| Input | Greedy | Optimal mask returned | Greedy operations | Compression operations |
| --- | --- | --- | ---: | ---: |
| Two paths in a four-cycle | `10` | `10` | 274 | 1,576 |
| Three pairs on five vertices | `100` | `011` | 378 | 2,246 |
| Two blossoms | `100` | `011` | 385 | 2,246 |
| Nine vertices with repeated edges | `10000` | `10000` | 599 | 3,383 |
| Five spoke pairs on seven vertices | `11000` | `00111` | 659 | 3,586 |
| Two independent gains on nine vertices | `110000` | `001111` | 780 | 4,321 |
| Seven spoke pairs on nine vertices | `1110000` | `0001111` | 926 | 4,926 |
| No vertices or labels | empty | empty | 15 | 106 |

These counts are observations of the functions whose general bounds are given by [`Greedy.run_spec`](../GMP/Greedy.lean#L126) and [`compress_spec`](../GMP/Reduction/Array/Build.lean#L138). In the two five-vertex examples, $m=3$ and $w=4$, so the bounds are $15+10(5)+94(3)+28(3)(4)=683$ and $106+65(5)+605(3)=2246$. The [exact compression charge](../GMP/Stable/Layout.lean#L67) uses the surviving counts as well. For the row with nine vertices and five input pairs, it is $106+59\cdot9+504\cdot5+101\cdot2+6\cdot4=3383$. The cost of the optimal selection by the full numerical tables is outside both columns.

## Checking the answers by hand

**Four-cycle.** The pairs are $(01,12)$ and $(23,30)$. Either pair is a path. Taking both closes the cycle. There are two optimal answers. The code selects the first.

**Length three.** Start with $(01,23)$. Either $(01,12)$ or $(23,34)$ creates a parallel pair with that choice. Together the two alternatives form the path from 0 to 4. The symmetric difference has cardinality three. The new selection has one more pair and is optimal.

**Two blossoms.** Keep the same first pair and use $(02,12)$ and $(24,34)$ as the alternatives. Adding either alternative to the first choice closes a triangle. Dropping the first choice and keeping both alternatives gives a spanning tree.

**Reduction and lifting.** On nine vertices the input is $(63,32)$, $(00,37)$, $(82,68)$, $(23,36)$ and $(57,75)$. The second pair contains a loop. The fourth has the first pair's key after sorting both endpoints and both edges. The last pair already contains two parallel edges. Compression retains labels 0 and 2 and gives vertices $2,3,6,8$ the new names $0,1,2,3$. The new array is `[2,1,1,0,3,0,2,3]`. Selecting both retained labels would place four edges on four active vertices. Either singleton gives the optimum one.

**Lengths five and seven.** Use a center 0 and $2k+2$ leaves. For each $j=1,\ldots,2k+1$ let pair $j$ consist of the spokes to leaves $j$ and $j+1$. Give the even $j$ first, followed by the odd $j$. Feasibility is equivalent to a matching on the path of leaves. Greedy selects the $k$ even positions. A matching of cardinality $k+1$ must cover all leaves, so the leftmost leaf forces the first edge. Repeating this argument gives the unique optimum of all odd positions. The two selections differ in all $2k+1$ pairs.

```sh
lake env lean --run examples/Paper.lean 7 0 2 0 3 0 4 0 5 0 1 0 2 0 3 0 4 0 5 0 6
lake env lean --run examples/Screen.lean 9 0 2 0 3 0 4 0 5 0 6 0 7 0 1 0 2 0 3 0 4 0 5 0 6 0 7 0 8
lake env lean --run examples/Paper.lean 0
```

## Deducing an exact answer from the fast theorem

A greedy pass can fall short by more than one. On nine vertices take

$$
(02,03),\ (06,07),\ (01,02),\ (03,04),\ (05,06),\ (07,08).
$$

The first pair blocks the third and fourth. The second blocks the fifth and sixth. The last four together use each leaf of the star exactly once. They give eight edges on nine vertices, and any solution containing either blocking pair has fewer than four pairs.

In [TwoGains.lean](../Tests/TwoGains.lean), the kernel checks the greedy mask `110000`. A separate argument proves that the last four pairs form the unique optimum. From the general theorem we obtain a single code tree with the scalar bound on all inputs which returns exactly `001111` on this array. The proof uses the output guarantee of that tree, so it does not require generating its lookup tables.

```sh
lake env lean -DwarningAsError=true Tests/TwoGains.lean
lake env lean --run examples/Screen.lean 9 0 2 0 3 0 6 0 7 0 1 0 2 0 3 0 4 0 5 0 6 0 7 0 8
```

The same nine-vertex data can be passed to `examples/Paper.lean`. The dense calculation returns `001111`, with 780 operations for the original-order greedy pass and 4,321 for compression. This separate calculation is slow even at six pairs.

The second command runs the initial branch of the fast algorithm. The first three fields are `001111 optimal 920`. The [first-branch proof](Screen.md) identifies these 920 events as the entire execution on this input.

## When an optimal first pass still triggers the search

With labels starting at zero, give the nine vertices four pairs

$$
 (01,02),\quad (01,03),\quad (01,04),\quad (56,78).
$$

Compare the following three masks in label order.

| Mask | Labels | What happens |
|---|---|---|
| `0011` | $\{2,3\}$ | The reverse scan takes two pairs. With $9>2\cdot2+2$ it cannot certify the answer by counting. |
| `1001` | $J=\{0,3\}$ | Simplification preserves the input. The increasing scan takes two pairs, and the solver returns this mask. |
| `0111` | $T=\{1,2,3\}$ | Compared with $J$, three bits change and the count goes up by one. Two copies of $01$ form a cycle. |

Both greedy solutions are optimal. Only one of the first three pairs can be used, and the last pair is disjoint from them. Even fixing every endpoint in $T$ cannot make it feasible. The [counterexample](../Tests/Nine.lean#L59) checks both the distance calculation and the role of feasibility in the certificate criterion.

The [actual prefix on this input](../Tests/NineSchedule.lean#L41) consists of 597 scalar operations through the scan and test, followed by two for dispatch. The continuation starts from the original endpoint array. At $\ell=\sqrt{9}=3$ the cap is one and the ordinary near procedure applies. Since $J$ is optimal, the table has zero successes. A fresh probe also misses. The terminal search certifies optimality. The three calls complete [one, two and four rounds](../Tests/NineSchedule.lean#L136), and their [bills cover these visits](../Tests/NineSchedule.lean#L195).

Write $a,b,c$ for the costs of those three calls in fixed-record operations. At that level the exact continuation bill is

$$
 3254+543+321+a+b+c=4118+a+b+c.
$$

This accounts for reduction and output recovery, the increasing scan, control and configuration, and the three calls. [`Guide.Nine.witnessed`](../Tests/NineSchedule.lean#L176) relates this calculation to one uniform program valid on every input. Its scalar execution appends the continuation's **scalar** events to the 599-event prefix. The quantities $a,b,c$ come from the actual calls. The proof keeps them symbolic, so no large tables have to be materialized.

## Cross-checking against an independent enumeration

The Lean [file interface](../examples/Reference.lean) processes many test cases in a single invocation. It calls the exact solver from [`GMP.Batch.maximum`](../GMP/Batch.lean#L66), then reports both checked subroutine counts, the retained original labels and the reduced endpoint array. The [comparison script](../examples/compare.py) uses just the Python standard library. It does the following on each valid input.

1. Construct an undirected adjacency list of the selected edge occurrences. In depth-first search, skip the occurrence used to enter the vertex. Another occurrence with the same endpoints is still present. This detects a loop, two parallel copies and ordinary cycles.
2. Enumerate all subsets of the pairs, including the empty subset. Compare the best cardinality against the returned feasible mask. A tie can yield a different mask.
3. Recompute each greedy acceptance by the same direct cycle test. Compare the entire greedy mask.
4. Recompute the set of distinct valid keys, choose their first labels and rank the incident vertices. Compare the original labels and every reduced endpoint.
5. Check both numerical inequalities on the observed charges.

```sh
lake env python3 -B examples/compare.py
lake env python3 -B examples/compare.py --extended
```

The default suite has 907 valid inputs and five malformed lines. It includes every one- and two-pair array on one or two vertices, every one-pair array on three vertices, every increasing triple of distinct canonical pair types on four vertices, 17 fixed examples and 80 seeded additional inputs. Eight valid inputs improve strictly on greedy. The extended suite has 22,578 valid inputs and the five malformed lines. It adds all two-pair arrays on three vertices, all increasing triples of the 45 nonloop pair types with two distinct edges on five vertices, and increases the seeded sample to 1,000. On these 22,578 inputs the computed optimum exceeded the increasing-order greedy size 1,606 times. The [initial branch of the fast solver](Screen.md) tries the opposite order, which gives a different count. The seed influences only which tests are chosen. The procedure is deterministic.

The larger run can take hours. The code under test uses dense numerical tables for the optimum, so the examples are suitable for small inputs. The proof of the sparse complexity bound is [the general theorem](../GMP.lean#L70).
