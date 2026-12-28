# Running the first branch of the fast algorithm

From the project root after `lake build GMP`, run

~~~sh
lake env lean --run examples/Screen.lean
lake env lean --run examples/Screen.lean 5 0 1 2 3 0 1 1 2 2 3 3 4
lake env lean --run examples/Screen.lean 5 2 3 3 4 0 1 1 2 0 1 2 3
lake env lean --run examples/Screen.lean --events 0
~~~

Give a vertex count followed by the four endpoints of each pair in input order. For multiple examples, use `--batch file`. Write one graph per line with a single ASCII space between natural numbers. A dash in the first output column denotes an empty mask. Malformed lines give `invalid`. Parsing, validating input and printing statistics take place outside the measured program.

[`GMP.screened`](../GMP.lean#L64) proves the guarantee used in [`GMP.main`](../GMP.lean#L70). The program is [`GMP.Screen.compile`](../GMP/Screen/Dispatch.lean#L25) applied to a fixed continuation. It first tries a forest in reverse order on the original labels and retains the original graph. It then tests the size of the resulting forest. A hit returns that mask. A miss passes the same input to the fixed continuation supplied in [`GMP.Screen.Guaranteed`](../GMP/Screen/Verify.lean#L44).

## Reading the answer

Throughout this guide $n,m$ count all original vertices and pairs, including isolated vertices and duplicates with different labels. A forest on $n>0$ vertices has at most $n-1$ edges. For a mask with $q$ selected pairs we therefore have

$$
q\le \min(m,\lfloor(n-1)/2\rfloor).
$$

[`GMP.Screen.full`](../GMP/Screen/Count.lean) tests whether $m\le q$ or $n\le2q+2$. With feasibility known, this is exactly equality in the displayed bound. For $n=0$ the only valid input has $m=0$, and the empty mask passes. [`GMP.Screen.optimum`](../GMP/Screen/Bound.lean#L9) proves that every successful test gives an optimum. The converse can fail. For example, two identical copies of the same two-edge path with two extra isolated vertices have optimum one, and the test on the five vertices rejects one.

[`GMP.Screen.probe`](../GMP/Screen/Dispatch.lean#L32) gives the mask and the entire scalar event list on a hit. [`GMP.Screen.exact_run`](../GMP/Screen/Dispatch.lean#L58) proves that this result agrees with the compiled procedure for every continuation. The guarantee fixes one continuation before seeing the graph. It follows that all successful observations come from one solver with the proved worst-case bound. [`GMP.Screen.execution`](../GMP/Screen/Dispatch.lean#L42) gives the list concatenation formula for a miss. On a miss the example displays the intermediate mask and the events through the branch guard. The fallback computation has not been evaluated.

The operations on indices on this branch are small. Valid endpoint addresses are below $4m$. Parents are vertex numbers and [component sizes](../GMP/Greedy/Forest.lean#L58) stay at most $n$. The last test uses $2q+2\le 2m+2$. In particular $n+4m+4$ bounds the indices and the intermediate arithmetic on a valid graph.

## A hand count

Let [$D$](../GMP/Screen/Exact.lean#L110) be the sum of all endpoint depths over the $m$ trials. Depth is the number of strict parent links traversed. Each trial reads the four endpoints against the same forest, even for a loop, repeated endpoint or rejected pair. The size and parent arrays change only after the whole pair passes. Equal sizes make the first endpoint's root the child of the second. The second link is chosen with the updated sizes.

One [root walk](../GMP/Screen/Find.lean) reads the length and binds it, for two events. Each iteration reads and binds a parent and compares and binds the result. A continuing iteration also has two guards and one increment. A terminal iteration has two guards. The cost of a walk from depth $d$ is therefore $8+7d$.

| Work | Scalar events |
| --- | ---: |
| Reading a pair of edges | 18 |
| Four root walks and the six pipe assignments | $38+7D_i$ |
| Predicting the links using the first one | 13 |
| Checking both edges and dispatching | 10 |
| Three assignments inside the offer | 3 |
| Converting the reverse index | 4 |
| Both committed links and the mask write, only on acceptance | 31 |

Here $D_i$ is the depth sum at trial $i$. The body costs $86+7D_i$ and a further 31 on success. The trial loop adds two events per iteration and one final guard. Reading the array length and deriving $m$, initializing all three arrays and connecting these phases give

$$
\begin{aligned}
\text{scan}&=14+10n+91m+31q+7D,\\
\text{check}&=14+5m+2q.
\end{aligned}
$$

The check reads the mask in label order. Each position costs three for the read, assignment and guard, two for loop control and another two if selected. There is one assignment between the scan and check, followed by one assignment and one branch guard to dispatch. The [exact price through dispatch](../GMP/Screen/Exact.lean#L224) is

$$
31+10n+96m+33q+7D.
$$

For $m=0$ the test succeeds after $31+10n$ events, including 31 on the zero-vertex input. With $n=3$ and a nonempty list consisting only of loops, the same test fails because $q=0$. The continuation finds no usable keys and returns $m$ false entries.

On a hit, [`GMP.Screen.observed_price`](../GMP/Screen/Exact.lean#L239) identifies this expression with the length of the entire observed execution. The formula uses the recorded parent states to describe the actual run. No second walk takes place in the solver.

[The weighted identity](../Tests/Profile.lean#L526) adds an arbitrary natural weight for each event in the already determined trace. Using the indicator of a single event class gives [all nine counts](../Tests/Profile.lean#L573) for every valid endpoint array, including the empty one. Each row below lists the coefficients of $1,n,m,q,D$ in the [count for one class](../Tests/Profile.lean#L488). Both field operations and field zero tests have count zero.

| Event | $1$ | $n$ | $m$ | $q$ | $D$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Arithmetic | 3 | 3 | 9 | 3 | 1 |
| Comparison | 2 | 0 | 9 | 1 | 1 |
| Logic | 1 | 0 | 3 | 0 | 0 |
| Load | 2 | 0 | 15 | 6 | 1 |
| Store | 0 | 3 | 1 | 5 | 0 |
| Assignment | 16 | 1 | 43 | 17 | 2 |
| Guard | 7 | 3 | 16 | 1 | 2 |

## Two orders of the same pairs

Take $A=(01,23)$, $B=(01,12)$ and $C=(23,34)$ on five vertices. In input order $A,B,C$ the trials run $C,B,A$. Pair $C$ joins 2 and 4 to 3. Pair $B$ first joins 0 to 1, then 1 to 3. The four depths at $A$ are $2,1,1,0$. The three trials have depth sums $0,1,4$, so $q=2$, $D=5$ and the total is 470. Reversing the input makes $A$ the first trial. Its two edges block both other pairs. Then $q=1$, $D=3$, and 423 events lead to a request to continue.

~~~text
5 0 1 2 3 0 1 1 2 2 3 3 4
5 2 3 3 4 0 1 1 2 0 1 2 3
~~~

The first three output fields give the mask, status and total. The next nine give arithmetic, comparison, field, zero test, logic, load, store, assignment and guard counts in that order.

~~~text
011 optimal 470 56 36 0 0 10 64 28 194 82
001 continue 423 51 33 0 0 10 56 23 173 77
~~~

## An optimum on which the test fails

The last two rows printed by the no-argument command use the [19-vertex example](TwoUpdates.md) in the order of the table and then in reverse order. With 15 pairs, even the unique eight-pair optimum fails the size test because $19>2\cdot8+2$. The graph has three connected components. Its maximum forest can have only 16 edges.

~~~text
000000011111111 continue 2212 260 186 0 0 46 316 112 898 394
000000000111111 continue 2104 248 178 0 0 46 298 102 852 380
~~~

In the first order the reverse scan takes the eight optimal pairs. Here $q=8$ and $D=41$. In the second it takes the six pairs of the initial forest. Here $q=6$ and $D=35$. The final answer in the second order must be `111111110000000`. In both orders the complete computation goes on to use the continuation. Only the cost up to the branch guard is displayed.

## Why the order of events matters

Prepend `--events` to the arguments, including `--events --batch file`, to print the ordered trace in the final column. For the graph with no vertices and no pairs the entire line reads

~~~text
- optimal 31 3 2 0 0 1 2 0 16 7 LXAXGXGXGXXGXGXLXGXCXAXAXCXBXXG
~~~

The letters `A C F Z B L S X G` correspond, in order, to the nine counts. For example, the opening `LXAX` reads and binds the endpoint array length, divides by four and binds the result. The closing `XG` binds the check result and tests it.

Consider the two lines

~~~text
5 0 3 1 2 1 3 3 4 0 1 2 3
5 3 0 1 2 1 3 3 4 0 1 2 3
~~~

The instances differ only in the orientation of one edge. Each gives `011 optimal 463 55 35 0 0 10 63 28 192 80`. Even all nine separate counts agree. [The regression](../Tests/Screen.lean) compares the actual lists. They first differ at position 342, numbered from zero. The first run advances to the next parent. The other has reached the root and binds a value for the next walk.

## Read the observed events

The [interactive trace viewer](operation-trace.html) uses eleven actual outputs of `examples/Screen.lean --events`. Save the HTML file and open it in a browser with JavaScript enabled. Everything is local. To compare its source records with a new execution after building the project, run these commands from the project root.

~~~sh
lake env lean --run examples/Screen.lean --events --batch docs/traces/inputs.txt > observed.txt
cmp observed.txt docs/traces/events.txt
~~~

The [inputs](traces/inputs.txt) and [entire observed lines](traces/events.txt) are in matching order. Events are numbered from one. Labels are numbered from zero. Read the mask in increasing label order even though the scan runs backwards.

| Example | Input feature | Scan mask | Decision | $D$ | Scalar events |
|---:|---|---|---|---:|---:|
| 1 | Path on five vertices | `011` | optimal | 5 | 470 |
| 2 | Same pairs in reverse order | `001` | continue | 3 | 423 |
| 3 | Three occurrences of $01$ | `0011` | continue | 4 | 599 |
| 4 | First edge $03$ | `011` | optimal | 4 | 463 |
| 5 | First edge $30$ | `011` | optimal | 4 | 463 |
| 6 | Eight-spoke star | `001111` | optimal | 13 | 920 |
| 7 | Parallel edges in one pair | `0` | optimal | 0 | 147 |
| 8 | A loop on three vertices | `0` | continue | 0 | 157 |
| 9 | Empty graph | empty | optimal | 0 | 31 |
| 10 | Second link $2\to3$ | `11` | optimal | 3 | 360 |
| 11 | Second link $3\to2$ | `11` | optimal | 2 | 353 |

On a trial the drawing shows the forest **before** the trial and both edges being tested. The graph, the names of the intervals and the parent paths are explanatory reconstructions from the input and decisions. The masks, decisions and sequences of event classes come from Lean. The per-trial cost includes its entry guard and loop increment. The count panel begins with the final failed loop guard and the binding that connects the scan to the count.

On `continue` the observed mask belongs to the scan. Only the cost through dispatch is shown. In example 2 a larger feasible set exists. In example 3 the scan has already found an optimum, and the [certified continuation](../Tests/NineSchedule.lean#L176) returns a different optimum. In examples 10 and 11, the tie rule for the second edge at the first trial changes an endpoint depth at the next trial. The difference is seven operations. In both inputs the first pair fixes vertex 2 in the same slot, whereas the second pair would require sending 2 to 3. A [permutation of all vertex names](Certified.md#what-survives-a-permutation-of-the-vertices), with all endpoint positions preserved, leaves the entire sequence of event classes unchanged for this scan and for each of the other three stopping tests.

## Independent comparison

~~~sh
lake env python3 -B examples/compare_screen.py
lake env python3 -B examples/compare_screen.py --extended
~~~

The [comparison](../examples/compare_screen.py) invokes [Lean](../examples/Screen.lean) in batch mode. It checks the mask against direct cycle tests in reverse order. It also uses a [separate union-by-size computation](../examples/screen_reference.py) to predict the nine counts from the four parameters $n,m,q,D$. Independently of these counts, it reconstructs the expected trace in order. The successful trials come from direct graph search. The Python code maintains explicit component sets to choose each link and follows parents to generate the trace of each walk. A mismatch reports the first discrepant position. These are counts of the Lean program's scalar events. The time taken by the Python script, the Lean interpreter and the list traversal for printing is outside this count.

The first command enumerates all subsets on 907 inputs. The second uses 22,578 inputs for this exhaustive check. It adds a depth test on nine vertices and 100 seeded examples with up to 256 vertices and 100 pairs, checked by direct cycle tests and the counting formula. Both commands also test seven malformed lines. For a separate computation of the optimum when the status is `continue`, see [the small-instance examples](Examples.md).

In the extended suite the two ordered traces agree at all 9,923,479 positions across 22,679 inputs. The tested branch completed 13,745 of the 22,578 exhaustive cases. In 7,200 more the intermediate choice already attained the optimum, and in 1,633 a better choice existed. On a failed test the implementation must continue in both situations. Of the 101 further depth tests, 25 stopped at this branch.


## Continuing beyond this branch

[Four stopping tests](Certified.md) preserve this first scan and every one of its events. They can also use component checks in both orders and a fixed small-instance search. The tests settle both orders of the 19-vertex example. The result and counts of the first test alone remain as printed above.
