# Executable stopping tests

A forest can be optimal even when it is smaller than a spanning tree. In the 19-vertex example the first test requires at least nine pairs. The largest feasible set has only eight. An alternative criterion is to check that **each input edge has both ends in the same component of the chosen forest**. This check certifies the unique maximum in both input orders in the example.

[Certified.lean](../examples/Certified.lean) runs several tests of the same [finite program](../GMP/Shortcut/Run.lean#L25). On success it gives the program's answer and counts its entire execution. It reports `continue` when the prefix alone does not suffice. For the separate exact implementation on small graphs see [Examples.md](Examples.md).

When many labels are copies of the same pair, one can also [simplify before testing](Compact.md). In that variant the cutoff applies to the retained labels. Its trace includes recovering the original answer.

## Reproducing the examples

After building the project, run

~~~sh
lake env lean --run examples/Certified.lean
~~~

The bit order follows the input labels. The last column gives the number of scalar events in each attempted test, including the assignment and branch after it.

~~~text
mask status events stages
- optimal 31 31
011 optimal 470 470
000000011111111 optimal 5753 2212+3541
111111110000000 optimal 8945 2104+3360+3481
0110 optimal 7687 540+833+803+5511
- continue 6439 1558+2463+2373+45
~~~

The first dash represents the unique empty mask. In the last line no answer is returned and the event count stops just before the general continuation.

The following graph reaches the fourth test. Insert `--events` after the file name to print the entire event list. Use `--batch PATH` to provide a text file with one graph per line. Each line consists of the vertex count and groups of four endpoints separated by single spaces, with zero-based indices. Invalid rows produce `invalid`.

~~~sh
lake env lean --run examples/Certified.lean 5 0 4 1 4 0 1 0 2 1 3 3 4 1 2 2 4
~~~

| Label | First edge | Second edge |
| --- | --- | --- |
| 0 | 04 | 14 |
| 1 | 01 | 02 |
| 2 | 13 | 34 |
| 3 | 12 | 24 |

All eight edges are different. Label 0 forms a triangle with each other label. Label 3 forms a triangle with label 1 and a four-cycle with label 2. Thus a greedy scan in either direction stops with one pair. Neither chosen pair spans the graph. Labels 1 and 2 together give the path $2,0,1,3,4$. Trial six of the fourth test tries precisely labels 1 and 2. The optimum mask is `0110`.


## Four tests

The [order](../GMP/Shortcut/Stages.lean) of the first three tests is fixed. The fourth has a cutoff $L$ fixed before the input. The example uses $L=8$, so it examines at most 256 candidates. Each test receives the original input, regardless of choices made in earlier scans.

1. Try labels from last to first. If the number $q$ of selected pairs satisfies $q=m$ or $n\le 2q+2$, stop. See [the size criterion](Screen.md).
2. Build the decreasing-order forest again and retain its parent table. Check all edge endpoints against this forest. Stop if they certify spanning.
3. Rebuild in increasing order and apply the same spanning test.
4. If $m\le L$, examine all subsets in order of their trial indices and return a best feasible mask. Otherwise return the original input to the general solver.

On a success the first test has exactly the same trace as the original size test. Its answer contains no disjoint-set table. The second test pays for building that table afresh. On a miss the attempted tests still contribute all their events.

### The spanning test

A nonloop edge with both endpoints in the same component has an incidence column equal to the sum of the columns on the path between its endpoints. A loop has the zero column. Thus if all edges pass, all incidence columns belong to the span of the $2q$ selected columns. For any other feasible set of size $k$, its $2k$ columns are independent in this space, so $k\le q$. [Criterion.lean](../GMP/SpanCheck/Criterion.lean) proves the rank argument. [Inspection.lean](../GMP/SpanCheck/Inspection.lean) connects it to the scalar loop.

The check visits every pair. Each visit reads the endpoints, walks from all four of them to the roots and compares the roots for both edges. It updates a Boolean flag. It performs the walks even if the flag was already false. If $D_i'$ counts the strict parent links traversed for pair $i$ in this final forest, the visit costs

$$
 18+(38+7D_i')+7+3=66+7D_i'
$$

before loop control. No variable-size component comparison occurs.


### The last test

The [code](../GMP/Enumerate/Front.lean) checks $m\le L$ *before* computing the loop bound. For $m>L$ it returns a discarded zero mask and a false flag, taking [$7+3m$ events](../GMP/Enumerate/Front.lean#L95) plus two for dispatch. For $m\le L$, $m$ scalar doublings starting at one give $2^m$. In trial $j$ the [restricted scan](../GMP/Enumerate/Scan.lean) visits labels from first to last. For the working copy $x$ of $j$, it saves the quotient by two and tests the remainder of the old $x$ modulo two. The [six events](../GMP/Enumerate/Scan.lean#L91) before any offer and loop control are division, assignment, remainder, assignment, comparison and guard. This extracts one decision at a time. The trial index contains no graph data. The graph, parent table and masks are ordinary arrays.

Every feasible subset appears as a candidate. In its trial every prefix is also feasible, so all its labels are accepted. Other trials also return feasible sets. The [comparison loop](../GMP/Enumerate/Winner.lean) retains the first maximum and its original-label mask. The incumbent comparison uses the two cardinalities. No whole-mask equality or order test is used.

## Why one procedure suffices

[`Shortcut.compile`](../GMP/Shortcut/Run.lean#L25) unrolls a fixed list of tests into ordinary compositions and branches of the scalar language. A test returns the input, a tentative mask and a flag. The next branch takes the mask on success and passes the input to the next procedure otherwise.

[`Shortcut.bounded`](../GMP/Shortcut/Bound.lean) proves by induction that a sequence of such tests returns a maximum or leaves the original input intact. Each test costs at most a constant multiple of [`Screen.overhead`](../GMP/Screen/Bound.lean#L27), including its two dispatch events. The constants add. For the four tests they are $1,2,2,8(2^L+1)$. The last depends on the chosen cutoff, so the asymptotic guarantee concerns each fixed $L$. Increasing $L$ as the input grows would require a new analysis.

[`Shortcut.guarantee`](../GMP/Shortcut/Verify.lean) composes the tests with the uniform solver. [`Shortcut.small`](../GMP/Shortcut/Full.lean) proves that the first four tests always suffice if $m\le L$. For any larger input they may also succeed. Their cost on a miss is added to the continuation's cost.

[The explicit bound](../GMP/Shortcut/Prices.lean) for the concatenated prefix, including every dispatch, is

$$
 \bigl(5+8(2^L+1)\bigr)
 \bigl(32+10n+105m+28m\,\mathrm{width}(n)\bigr).
$$

For $n>0$, $\mathrm{width}(n)=\lceil\log_2(2n)\rceil$. The [complete-run theorem](../GMP/Shortcut/Prices.lean#L53) applies directly to an array of $4m$ endpoints. If $m\le L$, exactly one pair consisting of an optimum mask and an event list agrees with the observer and is an execution for every continuation. The bound above applies to this entire list. The constant does not involve the general solver.


For display, [`inspect`](../GMP/Shortcut/Readout.lean) retains the boundaries between traces. The [equality of the observations](../GMP/Shortcut/Readout.lean#L31) applies even on malformed raw arrays. On success [`inspect_cost`](../GMP/Shortcut/Readout.lean) identifies the reported mask, concatenated list and sum of the stage lengths with the result and cost of the same unique execution, for **every** continuation. A choice of continuation is therefore unnecessary when running these examples.

## Comparing the event order

The [independent test](../examples/compare_certified.py) reconstructs the sequence of operation classes. It checks feasibility by DFS on edge occurrences. It separately tracks parent depths to recover the events and compares the returned size with exhaustive enumeration for every success. The test families include the five-vertex input above extended to eight and nine pairs, and graphs on which all four tests fail. Insert `--extended` after the script name for more cases.

~~~sh
lake env python3 -B examples/compare_certified.py
~~~

Event letters follow [the original screen](Screen.md). The display, graph generation, and exhaustive comparisons by the test harness are outside the algorithm. Only the events derived from its scalar execution contribute to the reported bound.

## What survives a permutation of the vertices

Replace every occurrence of a vertex $v$ by $\pi(v)$ for a permutation $\pi$ of the vertex set. Keep the labels, the two edge positions within a label and the two endpoint positions within each edge in their original order. For **any** fixed cutoff $L$, each of the [four tests](../Tests/VertexNames.lean#L21), even when run separately, returns the same tentative mask and decision and emits exactly the same list of event classes. An event records a kind of operation. It does not record the cell address or the value read.

To see why, compare the two [parent and size arrays](../Tests/Renaming.lean#L32). At positions $v$ and $\pi(v)$ the parents correspond under $\pi$ and the sizes agree. Each [walk](../Tests/Renaming.lean#L73) stops after the same number of strict steps. On a tie the same position in the edge determines the survivor. Thus an [offer](../Tests/Renaming.lean#L278) succeeds on both sides or fails on both sides. A successful offer preserves the correspondence after each link. The same argument applies in [either scan order](../Tests/RenameScan.lean) and with frozen parents. In the [enumeration](../Tests/RenameChecks.lean), trial indices refer to labels. Every score agrees, so strict comparison preserves the same incumbent, including through ties.

[The combined result](../Tests/VertexNames.lean#L54) includes the dispatch operations. At a hit the complete outputs and logs agree for any two continuations. At a miss each continuation receives **its own** original input. Equality of the two complete logs, including the outputs, then holds exactly when it holds for the two continuations on those inputs. For instance the [two 99-vertex encodings](../Tests/VertexNames.lean#L81) pass through all four stages at $L=8$. The stages cost 8,994, 14,121, 13,614 and 180 on each side, totalling 36,909.

The flag needs a separate argument. On three vertices compare the single pairs $(00,11)$ and $(00,12)$. The loop at vertex 0 excludes the pair in both instances. [The first 364 events](../Tests/VertexNames.lean#L138) agree in order, including both dispatches. The second test succeeds only on the first input, since the empty forest does not span the edge $12$. At $L=8$ both runs eventually return `0`, after 364 and 795 operations respectively. At $L=0$ the second input reaches the continuation after 579 operations.

Reversing one edge can change which root survives an equal-size link. The [two 360- and 353-event runs](Screen.md) illustrate the distinction.

## Exact cost at each exit

[The formula for an execution](../GMP/Shortcut/Formula.lean) uses the dimensions, tentative mask sizes and numbers of strict parent steps. None of the four expressions below is a cost supplied to the program. For every continuation the sum over the attempted stages, plus the continuation's cost on a miss, is the length of the very same event list as the one returned with the result. The proof uses [the order of the tests](../GMP/Shortcut/Accounting.lean) and the individual identities below.

In each greedy scan, let $q$ count acceptances and $D$ the total number of strict parent steps in all offers, including rejected ones. Use $D'$ for the total in the second pass over the same graph with the final forest held fixed. The quantities refer to the order used by the particular test.

| Test | Events up to and including its own dispatch |
| --- | --- |
| [Size](../GMP/Screen/Exact.lean#L224) | $31+10n+96m+33q+7D$ |
| [Spanning, decreasing](../GMP/SpanCheck/Exact.lean#L171) | $18+10n+159m+31q+7(D+D')$ |
| [Spanning, increasing](../GMP/SpanCheck/Exact.lean#L171) | $18+10n+155m+31q+7(D+D')$ |
| [Over the cutoff](../GMP/Enumerate/Exact.lean) | $9+3m$ |

Each spanning test pays $1+68m+7D'$ for inspecting the final forest. In the first pass using increasing indices saves two arithmetic operations and two assignments per offer. In the simple five-vertex example $(D,D')$ is $(6,8)$ in decreasing order and $(5,7)$ in increasing order. Both scans accept one pair.

When the fourth test runs the trials, let $p_j,q_j,D_j$ count offers, acceptances and strict steps in trial $j$. The selection, counting, comparison with the incumbent and loop control take

$$
17+10n+16m+82p_j+33q_j+7D_j.
$$

Summing the offers by label gives $2\sum_j p_j=m2^m$, including the case $m=0$. The [sum including preparation and dispatch](../GMP/Enumerate/Exact.lean) is

$$
13+7m+2^m(17+10n+57m)+33\sum_j q_j+7\sum_j D_j.
$$

For the five-vertex input the totals are $\sum_j q_j=17$ and $\sum_j D_j=27$. This gives $41+4720+561+189=5511$. The [regression](../Tests/Stopping.lean#L74) also tests the same input with $L=3$. There the last stage costs only $9+3\cdot4=21$ and the prefix costs 2,197 events.

In the extended comparison 13,748 cases ended after the first test, 164 at the second, 1,629 at the third and 7,046 at the fourth. Two reached the continuation. Across all 22,589 valid inputs the two implementations agreed at every one of the 30,892,395 event positions. Seven malformed rows were rejected by the parser. Several small example graphs occur in more than one family.
