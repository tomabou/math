# Testing the retained pairs

With a cutoff of eight, one can observe the complete execution on a graph with at most eight **usable pair types**, even if the input has thousands of labels. The cost includes reading the original graph and producing a bit for every label. The general procedure runs only if the tests fail on the reduced graph.

[`GMP.compact`](../GMP.lean#L119) gives one program for each fixed cutoff $L$. Its [statement](../GMP/Compact/Equation.lean#L40) combines optimality, the exact cost formula below, the [two asymptotic estimates](Simplified.md) and an equality describing the ordered trace. The cutoff is set before the input is supplied.

## A worked example

Use the four pairs $(04,14)$, $(01,02)$, $(13,34)$, $(12,24)$, where $ij$ denotes the edge with ends $i,j$. Repeat this list three times and add eleven isolated vertices. With the [observer](../examples/Simplified.lean) run

~~~sh
lake env lean --run examples/Simplified.lean 16 \
  0 4 1 4 0 1 0 2 1 3 3 4 1 2 2 4 \
  0 4 1 4 0 1 0 2 1 3 3 4 1 2 2 4 \
  0 4 1 4 0 1 0 2 1 3 3 4 1 2 2 4
~~~

The line `011000000000 optimal 15466` says that labels 1 and 2, numbered from zero, are selected. Their four edges form a tree on the five active vertices. Selecting three pairs would require six forest edges there. All later copies have zero bits.

A pair containing a loop or two parallel edges can never be selected. Among labels with identical unordered pairs of undirected edges, two cannot occur in a forest together. Replacing a selected label by the earliest copy preserves its two undirected edges, even when the four endpoint slots occur in a different order. The [stable sort](../GMP/Flat/Order.lean) identifies each group. [Marking](../GMP/Flat/Mark.lean) and [numbering](../GMP/Flat/Compress.lean#L34) restore input order among surviving labels and rank the active vertices. The reduced graph has five vertices and four pairs.

The [four tests](Certified.md) cost $540+833+803+5511=7687$ on this graph. The last test compares the results of sixteen trials. The simplification, dispatch and recovery together cost

$$
 131 + 59\cdot16 + 517\cdot12 + 116\cdot4 + 6\cdot5 + 3\cdot2 = 7779.
$$

Thus the trace contains 15,466 events. Add `--events` immediately before `16` to print every event class. With no arguments the example program prints six cases.

~~~text
mask status events
- optimal 120
00 optimal 1390
100 optimal 2363
0110 optimal 10681
011000000000 optimal 15466
- continue 14785
~~~

The first row has no vertices or pair labels. The final two rows both start with twelve labels. The penultimate row is the worked example on sixteen vertices, with four surviving labels. The last row consists of three disjoint copies on fifteen vertices, so all twelve labels survive. Its trace stops just before the general call. The dash in this row carries no claim about the optimum.

[A second check](../Tests/Cutover.lean) returns to the sixteen-vertex example with four surviving labels and changes the cutoff to three. The fourth test costs $9+3\cdot4=21$ and the observer stops at event 9,734. For this example, a continuation that handles four labels uses 5,511 events. Transferring its answer and restoring the output take another 242 events. The total is 15,487. The check compares every event with the concatenated logs. The difference of 21 from the earlier run is the unsuccessful cutoff check.

## What the trace measures

Let $N,M$ count the original vertices and pairs and let $a,k$ count the active vertices and retained pairs. Let $q$ count the selected labels in the original answer. Let $T$ be the sum of the [charges](../GMP/Shortcut/Formula.lean) for the attempted tests on the reduced graph. Let $U$ count the events of the general continuation if called. Assign zero to an absent part. The [exact equality](../GMP/Compact/Equation.lean#L28) for the complete run is

$$
  \begin{cases}
   120+59N+517M & k=0,\\
   131+59N+517M+116k+6a+3q+T+U & k>0.
  \end{cases}
$$

The [wrapper identity](../GMP/Stable/Price.lean#L49) needs only the length of the inner answer. Its [uniform bound](../GMP/Stable/Price.lean#L70) outside the inner call is $131+65N+636M$. Equality holds exactly when $M>0$, $a=N$ and $q=k=M$. Disjoint two-edge paths, each forming one pair, give examples.

| Part | Exact event count |
| --- | ---: |
| [Four stable passes with setup](../GMP/Stable/Order.lean) | $71+44N+351M$ |
| [Cumulative through marking](../GMP/Stable/Layout.lean#L39) | $83+47N+492M+15k$ |
| [Cumulative through rewriting](../GMP/Stable/Layout.lean#L67) | $106+59N+504M+101k+6a$ |
| [Prefix on a miss](../GMP/Stable/Miss.lean) | $111+59N+504M+101k+6a+T$ |
| [After receiving a nonempty reduced mask](../GMP/Stable/Lift.lean), including the links between calls | $20+13M+15k+3q$ |

For a nonempty reduction the assignment, evaluation of the test for zero labels and branching add five events after rewriting. A complete execution uses this prefix, then $U$ events on a miss, then the restoration in the last row. The [empty reduction](../GMP/Stable/Body.lean#L28) skips all four tests and returns $M$ false bits.

## Why the prefix can be observed

The [finite scalar program](../GMP/Compact/Program.lean#L50) is the mathematical algorithm. The observer exposes a part of its trace for testing. Each [plan](../GMP/Flat/Program.lean#L9) supplies code together with a proof that its answer and trace length match the costed procedure. In the wrapper each accessed cell has one scalar field. The inner call retains the full scalar trace even for records with several fields.

- On a success, the [certificate](../GMP/Compact/Certificate.lean#L31) proves that every choice of continuation has exactly the observed execution, including the restored output. [Completeness](../GMP/Compact/Certificate.lean#L51) guarantees this for $k\le L$. Larger instances may also succeed.
- On a miss, [the remaining problem](../GMP/Compact/Return.lean) has $k>L$. The observer saves the map of labels and the exact reduced input. [Resumption](../GMP/Compact/Observer.lean) adds the continuation and recovery once each. [The equality of traces](../GMP/Compact/Program.lean#L58) applies to every raw array and every continuation.

[The comparison program](../examples/compare_simplified.py) independently normalizes the pairs and sorts by comparison. It reconstructs the sequence of elementary operations, checks every event position, checks the lifted masks against the original graph and compares the resulting sizes with enumeration. On large repeated fixtures it enumerates the retained labels. To run the default comparison or the larger suite, use

~~~sh
lake env python3 -B examples/compare_simplified.py
lake env python3 -B examples/compare_simplified.py --extended
~~~

The [repetition proof](../Tests/Repeated.lean#L46) covers every cutoff $L\ge4$ on the sixteen-vertex example. Its general [key cover](../Tests/Repeated.lean#L18) only needs a list of labels accounting for every normalized key. The script also checks the original failed tests, with charges $1530+2439+2349+45$, before the comparison with the reduced call.

In the extended suite, 3,677 inputs had no surviving pair and 15,948, 2, 1,629 and 1,338 finished at the respective tests. One input reached the continuation. In total 22,595 inputs agreed on all 61,593,537 observed events. Seven malformed rows were rejected.

## A growing cutoff

Fix a nonnegative integer $L$ and put $S=1+N+M$. The program in [`GMP.adaptive`](../GMP.lean#L124) retains the original vertex count together with the data from simplification. It reads $M$ from the length of the label map and $k$ from the new endpoint array. It divides $S$ by four, rounding down, exactly $d=\max(k-L,0)$ times. A positive quotient permits enumeration. The same [two fixed bodies](../GMP/Adaptive/Program.lean#L27) work for every graph. The additional test precedes even the branch for zero retained pairs.

The [criterion](../GMP/Adaptive/Size.lean#L9) for permission can be written in either form

$$
4^d\le S\quad\Longleftrightarrow\quad k\le L+\lfloor\log_4 S\rfloor.
$$

Only the divisions are executed. Each [intermediate quotient](../GMP/Adaptive/Test.lean#L38) is at most $S$. On the permitted branch, [the square](../GMP/Adaptive/Size.lean#L16) of each trial count obtained by doubling is at most $4^L S$. Selecting the next candidate still reads one digit at a time.

On a positive test the fourth stage compares the pair count with itself. The first three stages are unchanged. On a negative test the ordinary cutoff $L$ applies. The [run comparison](../GMP/Adaptive/Compare.lean#L82) gives the same answer as this choice of fixed cutoff and adds exactly $17+4d$ events. The two parameter calculations use five each, with two assignments. The loop uses $4d+1$, the assignment and test for positivity use two, and the final transfer and branch another two.

If permission is granted, the [entire execution](../GMP/Adaptive/Success.lean#L55) is observable. The four tests cost at most

$$
 (5+8(2^k+1))(32+10a+105k+28k\,w(a)) \le 14112\cdot4^k.
$$

Indeed $a\le4k$, $w(a)\le 2a$ and $(k+1)^2\le3\cdot2^k$. The [bound](../GMP/Adaptive/Growth.lean#L33) and the [wrapper estimate](../GMP/Adaptive/Rate.lean#L19) give a total of at most $(640+14112\cdot4^L)S$. If permission is denied, only a linear charge was added. Thus the [uniform theorem](../GMP/Adaptive/Solver.lean#L14) includes both asymptotic bounds and this explicit estimate on the permitted branch.

The permitted branch can need all four tests for arbitrarily large $k$. Use $t\ge1$ disjoint copies of the four-pair example and append fresh copies of the first pair until $M=4^{4t}$. Then $a=5t$ and $k=4t$. Each greedy order on the surviving labels selects $t$ pairs, falling short of the size test since $5t>2t+2$. Neither forest spans even one of the copies. The fourth test enumerates all masks since $S\ge4^k$.

[The boundary test](../Tests/Adaptive.lean) has $L=2$ and the same four pairs as above, each occurring once. With ten vertices one has $S=15$. Two divisions give zero and the observer stops at event 5,373. With eleven vertices $S=16$, so two divisions give one. The solver returns `0110` after 11,060 events. In both runs the test file compares the entire observed event list with the fixed-cutoff computation and the 25 inserted events.

## A connected pair of inputs at the same boundary

[The two connected examples](../Tests/Connected.lean#L23) have seven pair labels apiece. Keep the original four labels first. Add two parallel edges as a pair for each of $05$ and $56$. The last pair consists of two copies of $23$ on seven vertices, or two copies of $67$ on eight vertices. Each graph is loopless with maximum degree five, and all seven unordered pair types are distinct. The last three pairs disappear, leaving the same four labels.

| $N$ | $S$ | Through simplification | Additional test | Empty check and dispatch | Reduced tests | Observed total |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 15 | 4,481 | 25 | 5 | 2,197 | 6,708 before the continuation |
| 8 | 16 | 4,540 | 25 | 5 | 7,687 | 12,434 including 177 for restoration |

The [first run](../Tests/Connected.lean#L151) can also be completed by supplying a continuation for four labels. This gives $6708+5511+177=12396$ events. Both executions return `0110000`. A [separate check](../Tests/Connected.lean#L82) recolors components for every one of the 128 masks. Its only feasible choices are the empty set, one of the first four labels, or the second and third together.

For $t$ disjoint copies after simplification, each local mask occurs $16^{t-1}$ times in the full enumeration. The [sixteen individual counts](../Tests/Connected.lean#L97) sum to 17 accepted pairs and 27 strict links. [The two arithmetic identities](../Tests/Connected.lean#L191) simplify the counts in Section 16 for the complete execution and the prefix before a transfer.
