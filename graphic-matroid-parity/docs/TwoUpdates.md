# A coordinate that survives a change of terminal

A shell in the fixed root table can grow even as every input pair on its previous terminal path disappears. In this example its height jumps from one to five. The first path uses the pair $A$ and the second omits it. Deleting the coordinate of $A$ from the projected representation would wrongly reject the second extension.

The example in §9.1 of the paper illustrates the cofactor formula in §4, the admissible exits and cumulative minors in §§5–6 and rule T in §8. Run [the independent checker](../examples/two_updates.py) in the `graphic-matroid-parity` directory with Python 3.9 or later.

```sh
python3 examples/two_updates.py
```

The script uses only the standard library. It checks a particular choice of initial forest, search orders and two extensions in the paper's comparison table. The formal solver makes its own choices, including how to break ties. There is no claim that it visits this particular state or takes these pivots.

## An instance on 19 vertices

Use vertices $0,\ldots,8,a,b,c,d,e,f,g,h,i,j$. Each entry $uv$ is an edge. Subscripts $0,1$ on a capital letter specify its first and second occurrences. For instance $A_0$ and $B_0$ are distinct parallel edges.

| Pair | First | Second | Pair | First | Second | Pair | First | Second |
|---|---|---|---|---|---|---|---|---|
| C | 01 | 02 | D | 03 | 04 | G | 07 | 06 |
| X | 0a | 0b | Z | 0c | 0d | V | 0e | 0f |
| A | 65 | 1a | B | 65 | 02 | F | 05 | 03 |
| E | 04 | 01 | L | 58 | 07 | Y | 0b | 0c |
| U | 0d | 0e | W | gh | 0f | N | ij | 0a |

Take $J=\{C,D,G,X,Z,V\}$. Complete the forest to a tree by joining a new vertex $o$ to $0,5,8,g,h,i,j$, in this order. Write $\sigma_v$ for source $ov$. Of the $\binom{15}{7}=6435$ seven-pair sets, 29 are forests. The minimum size of their symmetric difference with $J$ is seven.

We use length $\ell=7$ and illustrate rule T. To place the example in the J3 range of the batch policy, take six disjoint copies with one common completion vertex $o$. Each fundamental cycle stays in a single copy together with $o$, so the numerical tests below can use just one copy. For $n=114$ we have $n^{3/13}<7\le n^{999/2000}$ and the cap is

$$
\left\lfloor\min\left\{(n^{63/64}/7)^{2/5}, n/49\right\}\right\rfloor=2.
$$

## Freezing the table

Use row-major order on the table, taking the first slot of each pair before the second. The first Grow gives the low scan list $A_1,B_1,F_1,L_1,W_1,N_1$. In the next Grow, $A_1$ discovers $C$ and $X$, $F_1$ discovers $D$, $L_1$ discovers $G$, and $W_1$ discovers $V$ via $V_1$. The only Join across blocks at this point is $C_1,B_1$. Its common position is $\sigma_0$. It retires $A_0$, inserts bud $\xi$ and tip $\tau$, and creates a shell with pairs $A,B,C$ at date three. The path to $C_0$ becomes

$$
\sigma_0\,\xi\,\tau\,B_0\,B_1\,C_1\,C_0.
$$

At level two the order is $C_1,X_1,D_1,G_1,V_0,C_0$. The next Grow discovers $Y,E,U$ from $X_1,D_1,V_0$, respectively. The Join $E_1,C_0$ again has common position $\sigma_0$. It retires $F_0$ and uses $\xi$ as its other head. Write $p,q$ for the new bud and tip. The new maximal shell $H$ has pairs $A,B,C,D,E,F$, tip level zero and date five. The two terminal paths of interest are

$$
\begin{aligned}
P(A_1)&=\sigma_0\,p\,q\,\xi\,\tau\,A_0\,A_1,\\
P(\xi)&=\sigma_0\,p\,q\,F_0\,F_1\,D_0\,D_1\,E_0\,E_1\,C_0\,C_1\,B_1\,B_0\,\tau\,\xi.
\end{aligned}
$$

Their changed sets inside $H$ are $Q_1=\{A\}$ and $Q_2=\{B,C,D,E,F\}$. At height one the shell stays open under rule T. Its only proper descendant excludes its own bud $\xi$, so moving to $\xi$ is permitted.

## The missing coordinate

The first insertion puts the unit of $A_0$ at $\xi$. The second replaces it by the sum of the units of $A_0$ and $F_0$. In particular, the paths of three original units through the dictionary are

$$
D(A_0)=(\xi,p),\qquad D(B_0)=(B_0,\xi,p),\qquad D(F_0)=(p).
$$

The full cofactor at $Q_1$ is supported on $A_1$. At $Q_2$ the support is $\{B_0,F_0,\xi\}$. To check the second assertion, sum these three columns on $V(Q_2)\cup\{\xi,\tau,q\}$. The tip $\tau$ sees $B_0$ and $\xi$, while $q$ sees $F_0$ and $\xi$. The three columns lie on the nontree side. Every selected tree position in the shell also reads zero in the sum. This gives a kernel vector with coefficient one at $\xi$. Deletion of $\xi$ gives a nonsingular matrix, fixing the cofactor uniquely.

Thus the original part is $\beta=\mathbf e_{B_0}+\mathbf e_{F_0}$. Projection to height five keeps $F_0$ and $\xi$ since $B_0$ has level three. The retired position $F_0$ now represents zero, leaving

$$
r_H(Q_2)=\mathbf e_{A_0}+\mathbf e_{F_0}.
$$

Of these two, only $A_0$ reads $G_1=06$ in the initial tree. The path between the ends of $A_0=65$ uses $06$, while the path for $F_0=05$ avoids it. Restricting the answer to coordinates in $V(Q_2)$ would lose this entry. The script checks both the augmented and the bordered cofactor formulas for all 64 subsets of the six pairs in $H$.

## Two successful extensions

Write $r_j$ for the private entrance of step $j$ and $z_j$ for its zero exit. The five records chosen for $H$ are $(p,A_1),(r_2,z_2),(r_3,z_3),(r_4,z_4),(r_5,\xi)$. The second extension adds the last four. The table lists the two rows and then the two columns of each test.

| Level | First extension | Second extension |
|---|---|---|
| 0 | $(\sigma_0,\sigma_g)$ against $(p,W_0)$ | $(\sigma_5,\sigma_i)$ against $(L_0,N_0)$ |
| 1 | $(A_1,W_1)$ against $(X_0,V_1)$ | $(L_1,N_1)$ against $(G_0,r_2)$ |
| 2 | $(X_1,V_0)$ against $(Y_0,U_1)$ | $(G_1,z_2)$ against $(\xi,r_3)$ |
| 3 | $(Y_1,U_0)$ against $(Z_0,Z_1)$ | $(r_5,z_3)$ against $(z_4,r_4)$ |

All four first pivots are identity matrices. At level one of the second extension the initial block is $\operatorname{diag}(1,0)$. The Schur term in the lower right is one, using the contacts from $N_1$ to $X_0$ and from $A_1$ to $r_2$ through the first pivot. The four residual blocks are again identities. At level two the contact $G_1,\xi$ uses the coordinate of $A_0$ computed above. Truncating to $V(Q_2)$ changes the residual block to $\operatorname{diag}(0,1)$, which would reject this valid extension.

This check concerns deletion from the **projected vector**. The original part $\beta$ here uses the two labels $B_0,F_0$. Since $B_0$ is parallel to $A_0$, it gives the same initial contact with $G_1$. In general $\beta$ can have more than two entries. The [seven-vertex calculation](../Tests/Crossed.lean#L357) shows this for a local choice.

The first success gives the seven-pair forest $\{C,D,G,A,Y,U,W\}$. The second gives the eight-pair forest $\{B,F,E,L,Y,U,W,N\}$. In the cumulative table $A_1$ is now linked to $r_2$. Only the last path of the shell is decoded, but its external contact still uses the whole frozen dictionary.

The two forests differ from $J$ in seven and fourteen labels, respectively. They differ from each other in nine labels. The two extensions use **one** table. After decoding the first forest, a fresh search on this copy would need length nine to reach the unique optimum.

The checker also enumerates all eight-pair sets. Only the second selection is feasible. Any larger feasible set would contain several feasible eight-pair subsets, so this forest is the unique maximum on the 19 vertices.

### A short uniqueness certificate

Read the table one row at a time, from left to right. Designate the first edge of each of the first eight pairs, up to and including $B$, and the second edge of each remaining pair. Group pairs with identical designated edges. The eight groups are

$$
\{A,B\},\{C,E\},\{D,F\},\{G,L\},\{X,N\},\{Z,Y\},\{V,U\},\{W\}.
$$

A forest uses at most one pair per group, since two give parallel edges. In an eight-pair forest every group is represented. It must use $W$, which rules out $V$ by the edge $0f$. This forces $U$, then $Y$, then $N$ by the same argument on $0d$ and $0b$. Either $C$ or $E$ supplies $01$. Together with $0a$ from $N$, this rules out $A$ by the triangle $01a$. Thus $B$ is forced, excluding $C$ via $02$. We get $E$, excluding $D$ via $04$ and forcing $F$. The edges $65$ and $05$ from $B,F$ now forbid $G$ by the triangle $056$, forcing $L$. These choices form a forest. Every edge except $05$ has a private leaf, and $05$ by itself is acyclic.

### What the general program must return

In [`Tests/Nineteen.lean`](../Tests/Nineteen.lean), [`unique`](../Tests/Nineteen.lean#L97) proves this characterization. [`lower`](../Tests/Nineteen.lean#L220) proves that every feasible choice of at least seven pairs differs from the initial set in at least seven labels. The [witness](../Tests/Nineteen.lean#L253) attains this distance.

There are two orders for the same fifteen pairs. The second reverses the order of the pairs without changing the endpoints within a pair. The screen tries labels from the end. A [feasible suffix maximal by inclusion](../Tests/Nineteen.lean#L320) is exactly what it selects. Every trial within the suffix succeeds by heredity. Each later trial fails by maximality, so the selection stays fixed. The [displayed order](../Tests/Nineteen.lean#L393) has the optimum as a suffix. The [reversed order](../Tests/Nineteen.lean#L409) has the initial six-pair forest as a suffix, maximal by the distance bound. Both fail the size test since even $2\cdot8+2$ is smaller than 19.

The [output theorem](../Tests/Nineteen.lean#L493) gives one uniform solver and one continuation. On both orders the solver and continuation must return exactly the unique optimum, as shown in the last column.

| Input order | Prefix mask | Events through guard | Whole solver and continuation |
| --- | --- | ---: | --- |
| Table above | `000000011111111` | 2,212 | `000000011111111` |
| Reversed | `000000000111111` | 2,104 | `111111110000000` |

The [executable prefix](Screen.md) prints the middle two columns. The conclusion for the whole solver follows from uniqueness independently of the frozen table's tie breaking.

### Executing the two orders

The two additional scans in [`Shortcut.stages`](../GMP/Shortcut/Stages.lean) settle the example before the continuation. Each builds a greedy forest, then [walks to the four representatives](../GMP/SpanCheck/Inspection.lean#L29) at each original pair. When both ends of every edge have equal representatives, all incidence columns lie in the span of the chosen columns. The columns selected by a feasible set of $q$ pairs span a space of dimension $2q$. Every feasible competitor therefore has at most $q$ pairs, proving [optimality](../GMP/SpanCheck/Criterion.lean#L33).

The eight-pair forest has three components. One consists of $0,\ldots,8,a,\ldots,f$, and the other two are $g,h$ and $i,j$. In the first component every nonzero vertex is adjacent to 0 or reaches it via 5. The other two components each consist of one edge. Thus [two steps suffice](../GMP/SpanCheck/Witness.lean#L21) for a proof of spanning. The parent map used in [the proof](../Tests/Nineteen.lean#L512) is independent of the parent pointers built by the scan.

| Input | First size test | Decreasing span test | Increasing span test | Total events |
| --- | ---: | ---: | ---: | ---: |
| Displayed | 2,212 | 3,541 | skipped | 5,753 |
| Reversed | 2,104 | 3,360 | 3,481 | 8,945 |

Each test includes its own assignment and dispatch guard. In particular the decreasing span test pays again for building the decreasing forest. The [executable checks](../Tests/Nineteen.lean#L547) compare masks, flags and counts. The [execution theorem](../Tests/Nineteen.lean#L606) gives the exact masks and the full event lists through the successful check for **every** choice of further checks and continuation. Neither input reaches any later stage.

## A variation with a restart

A change from $0d$ to $3d$ in one occurrence adds one contact at level sum seven. With 42 additional pairs the graph is connected and the cap is two. [Three choices on the same input](Restart.md) show how the first witness can affect the need for another search at this length.
