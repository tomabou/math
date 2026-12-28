# Why an exhausted table can leave another shortest gain

A batch of length seven can exhaust its table with another gain still available. The following choices use the same connected input. The central record and the witnessing rows both matter.

| First comparison | Shell height after one success | Result on this table |
|---|---:|---|
| Step four using $U_0$ | 4 | The shell closes. All 37 remaining direct records fail. A fresh search still finds a gain of length seven. |
| $Z$ with terminal $A_1$ | 1 | The shell stays open. A second extension reaches the optimum. |
| Step four using $r_5$ | 5 | The shell closes. An extension using only direct records reaches the optimum. |

In the first order the batch stops after $i=1$ success, below the cap $b=2$. The remaining gain at this length is exactly $v=1$. This attains the rule T bound of §8. The other two choices reach the optimum on the second success in one batch. The orders of queries and witnesses can be fixed in advance. We do not claim that a particular compiled solver selects one of these chains.

Run [the standalone checker](../examples/restart.py) with Python 3.9 or later. It uses only the standard library.

```sh
python3 examples/restart.py
```

To check the optional stopping tests in a built checkout, use the same input in [Certified.lean](../examples/Certified.lean). The option `--input` prints the vertex count 99 followed by the [228 endpoint numbers](../Tests/Nineteen.lean#L861). Here $a,\ldots,j$ are numbered 9 through 18 and $u_1,\ldots,u_{80}$ are numbered 19 through 98.

```sh
lake env lean --run examples/Certified.lean $(python3 examples/restart.py --input)
```

```text
- continue 36909 8994+14121+13614+180
```

The 36,909 events cover just the initial size check, the two span checks and the cutoff check at eight pairs, including dispatch. The status indicates that the composed program would pass the original graph to its continuation.

## The connected input

Start with the 19 vertices $0,\ldots,8,a,\ldots,j$. Read the table by rows from left to right. Each cell gives the two edges of one pair. The subscripts 0 and 1 denote their order. Relative to [TwoUpdates.md](TwoUpdates.md), only $U_0$ changes, from $0d$ to $3d$. The [altered input](../Tests/Nineteen.lean#L640) in Lean uses this order.

| First pair in the row | Second pair | Third pair |
|---|---|---|
| $C=(01,02)$ | $D=(03,04)$ | $G=(07,06)$ |
| $X=(0a,0b)$ | $Z=(0c,0d)$ | $V=(0e,0f)$ |
| $A=(65,1a)$ | $B=(65,02)$ | $F=(05,03)$ |
| $E=(04,01)$ | $L=(58,07)$ | $Y=(0b,0c)$ |
| $U=(3d,0e)$ | $W=(gh,0f)$ | $N=(ij,0a)$ |

Add 80 vertices $u_1,\ldots,u_{80}$. Append $P_j=(0u_{2j-1},0u_{2j})$ for $j=1,\ldots,40$, then

$$
 R_g=(0g,u_1u_3),\qquad R_i=(0i,u_5u_7).
$$

The edges $0g,0i$ connect the edges $gh,ij$ to the main component. [Every vertex](../Tests/RestartPaths.lean#L311) is within two edges of 0. All added edges have distinct endpoint sets and none repeats a core edge. The core has parallel occurrences such as $A_0,B_0$. There are no loops, internally parallel pairs, duplicate unordered pair types or isolated vertices. Thus [simplification](../Tests/Nineteen.lean#L1121) keeps all $n=99$ vertices and $m=57$ pairs.

Write $P$ for the set of all forty spoke pairs. The increasing greedy scan takes $P$ together with $J=\{C,D,G,X,Z,V\}$. We display only the core labels when $P$ stays fixed.

## Size, distance and policy

A forest contains [at most forty additional labels](../Tests/Nineteen.lean#L921). Each of the disjoint triples $\{P_1,P_2,R_g\}$ and $\{P_3,P_4,R_i\}$ contains a triangle, so each supplies at most two. The remaining 36 labels contribute at most 36.

Enumerating the $2^{15}$ core masks gives 33 feasible seven-pair masks, of which four attain the minimum distance seven from $J$. The other distances are nine for nine masks, eleven for ten and thirteen for ten. There is just one feasible eight-pair mask,

$$
 T=\{B,F,E,L,Y,U,W,N\},\qquad |J\triangle T|=14 .
$$

The arguments in §9.1 also work with one amendment. Unless $U,Z$ coexist, [moving the endpoint](../Tests/Nineteen.lean#L672) preserves feasibility. If $U,Z$ coexist, $V$ is absent by the edge $0e$, and both $D,F$ are absent by the triangle $03d$. With at most two removals from $J$ this leaves $C,G,X,Z$, excluding $A,B,E,L,Y,N$. Only $U,W$ can be added. In an eight-pair solution one of $D,F$ must supply $03$, so $U$ again excludes $Z$. The new edge $3d$ attaches $d$ as a leaf in $T$. On the core, Lean proves the [distance bound](../Tests/Nineteen.lean#L790), [uniqueness](../Tests/Nineteen.lean#L747) and [optimality](../Tests/Nineteen.lean#L752).

The [optimum of the whole graph](../Tests/Nineteen.lean#L1081) is 48, attained by $P\cup T$. From the initial 46 pairs, a gain of one requires at least seven changes in the core. A gain of two requires all fourteen changes. The [distance inequality](../Tests/Nineteen.lean#L1050) forces a tight extension to [retain every added choice](../Tests/Nineteen.lean#L1066). Restricting a forest to the core is valid even though the graph is connected.

The core optimum is unique. The full graph has nine optima. A maximum must take all 36 unrestricted spoke pairs and two labels from each triple. The checker confirms that each of the nine resulting selections with the core optimum is a forest. For example, the decreasing greedy pass takes $T$, all spoke pairs except $P_1,P_3$, and both $R_g,R_i$, giving 48 pairs. Both $57>48$ and $99>2\cdot48+2$, so the initial size test fails. Neither greedy forest spans the graph, since even 48 pairs give only 96 edges on 99 connected vertices. The optional span checks also fail. The length-seven batch belongs to J3 because

$$
 99^3<7^{13},\qquad 7^{2000}\le99^{999}.
$$

The cap is two, since $\lfloor99/49\rfloor=2$ and $2^{160}7^{64}\le99^{63}<3^{160}7^{64}$. Lean checks the [range](../Tests/Seven.lean#L91), [cap](../Tests/Seven.lean#L102) and [configuration charge](../Tests/Seven.lean#L78) of 665 fixed-record operations. The [two-table cost calculation](../Tests/Seven.lean#L145) assumes two exhaustions with a positive and then a negative length test. Under those outcomes the phase adds 707 fixed-record operations to the four backend calls, including configuration.

### Reproducing the component roots

The labels in the worked search refer to names of vertices. The `--input` encoding gives $u_{80}$ the largest index. To obtain the displayed sources using the [maximum-index rule](../GMP/Tree.lean), number $0,5,8,g,h,i,j$ last, in that order. The option `--ordered-input` prints exactly this renumbering. It gives the same cost and outcome for the four stopping tests. The example checks the roots for both numberings. With the original numbering the large component has root $u_{80}$ at both stages.

The numbering fixes the source order. On the frozen table used here, the [query array](../GMP/Shell/Registry.lean#L62) lists the [record](../GMP/Panels/VirtualTile.lean#L23) at $D_0$ before $Z$. Different witness rows can succeed at the first query. The row $r_5$ makes step four intermediate, so that step can use its zero copy. Trying $Z$ first illustrates a different permitted order. We do not predict the witness returned by a particular implementation.

```sh
lake env lean --run examples/Certified.lean $(python3 examples/restart.py --ordered-input)
```

## One frozen table

Complete the forest with edges $\sigma_v=ov$ for $v=0,5,8,g,h,i,j$ in that order. The added spokes are already tree edges. Besides the core discoveries, the first Grow reaches $R_g,R_i$ from $\sigma_0$. Their lower slots reach just $P_1,P_2$ and $P_3,P_4$, respectively, in the next Grow. The other 36 spoke pairs remain unseen.

The only change to a core fundamental path adds the edge $D_0=03$ to the path for $U_0$. The resulting contact $U_0D_0$ has level sum seven. The Joins at dates three and five are unchanged. They retire $A_0,F_0$, inserting the auxiliary pairs $\xi,\tau$ and $p,q$ in turn. The maximal shell $H$ has tip level zero and contains $A,B,C,D,E,F$.

| Terminal | Changed pairs in $H$ | Height |
|---|---|---:|
| $A_1$ | $A$ | 1 |
| $D_0$ | $B,C,D,E$ | 4 |
| $\xi$ | $B,C,D,E,F$ | 5 |

For each of these paths the terminal is the only scanned position with nonzero cofactor at the target level. The checker verifies this by Pfaffian expansion. Let $r_j$ denote the private entrance of step $j$ and $z_j$ its zero exit.

## Trying the shell with the row $U_0$

Choose $(r_4,D_0)$ first at the center. Use zero exits on the first three steps. These four two-by-two blocks are identity matrices.

| Depth | Rows | Columns |
|---|---|---|
| 0 | $\sigma_0,\sigma_g$ | $p,W_0$ |
| 1 | $z_1,W_1$ | $r_2,V_1$ |
| 2 | $z_2,V_0$ | $r_3,U_1$ |
| 3 | $z_3,U_0$ | $r_4,D_0$ |

The last pivot uses the new contact. The [core forest](../Tests/Nineteen.lean#L684) becomes $J'=\{G,X,Z,B,E,U,W\}$. Height four closes $H$ under rule T. The remaining central records are $Z,P_5,\ldots,P_{40}$. The only unused direct row at depth three is $Y_1$. No two-row minor can succeed. The checker also verifies a zero residual column for each of these 37 records.

Nevertheless $|J'\triangle T|=7$. The seven flips remove $G,X,Z$ and add $F,L,Y,N$. They increase the full selection from 47 to 48 pairs. Every improvement must use the core optimum, so no shorter gain is possible. The [core restart theorem](../Tests/Nineteen.lean#L805) proves these distances and the change from four to five labels in the shell. Holding its height at four precludes any further gain. The [connected instance theorem](../Tests/Nineteen.lean#L1092) proves the same obstruction and distances for the full 99 vertices.

### Checking the fresh length test

Keep the five surviving completion edges at $5,8,h,i,j$ in their previous order. With the prescribed numbering, $5$ is now the maximum of the component containing $0$, and $h$ the maximum of the component containing $g$. The first three rounds of a fresh search find no eligible Join. In the fourth round, $Z_0$ meets $Y_1$ on the paths

$$
\begin{aligned}
 &\sigma_5\,L_0\,L_1\,G_0\,G_1\,F_0\,F_1\,Z_1\,Z_0,\\
 &\sigma_i\,N_0\,N_1\,X_0\,X_1\,Y_0\,Y_1 .
\end{aligned}
$$

The sources differ, so the test succeeds. This test does not itself change the forest. Rebuilding a table from the first three rounds puts $Z$ at the center. With these two sources the successive column pairs $(L_0,N_0),(G_0,X_0),(F_0,Y_0),(Z_1,Z_0)$ give four identity blocks and realize the gain.

### Where the old table stopped

The obstruction is precisely the closed step. Temporarily allow step five. For the second extension choose $\sigma_5,\sigma_i$ and successive column pairs

$$
 (L_0,N_0),\quad(G_0,X_0),\quad(\xi,Y_0),\quad(Z_1,Z_0).
$$

Take mates of the two columns at each noncentral depth to get the next two rows. The last rows are $r_5,Y_1$. The initial entry at $r_5,Z_1$ is zero and becomes one by the Schur correction through $D_0,U_0$. All four residual blocks are identities. This calculation is a comparison with the closure lifted. The actual rule closes $H$, exhausts this table below the cap and requires a fresh length test.

The test reports existence. A new three-round table takes the gain. The fresh test after that table fails. In this order the total at length seven is $3+4+3+4=14$ rounds. In each of the next two orders the table sizes are still three rounds, but only the final test is needed, for $3+3+4=10$ rounds.

## Two choices that reach the optimum within one batch

### Trying $Z$ first

Instead take the two chains in [TwoUpdates.md](TwoUpdates.md#two-successful-extensions), now on the modified connected graph. Their first terminal is $A_1$, giving $\{C,D,G,A,Y,U,W\}$. The shell stays open at height one. The next terminal $\xi$ lies outside the sole proper descendant, so the move is permitted. The second chain uses the central record $(r_4,z_4)$ and ends at height five. Rule T checks closure after each whole extension. These two extensions reach $P\cup T$ in one batch. Filling the cap starts another table at length seven immediately. This table has no gain because the selection is already optimal. The fresh four-round test after this second table fails. The core masks differ from $J$ in seven and fourteen labels, but from each other in nine. Tightness is measured from the start of the batch.

### Changing one witness for the same central query

The first central pair $(r_4,D_0)$ does not by itself force a restart before the next gain. Against $D_0$ take its following private entrance $r_5$ in place of $U_0$. With $\sigma_0,\sigma_5$ as the sources, one successful chain has the column pairs

$$
 (p,L_0),\quad (r_2,G_0),\quad (r_3,\xi),\quad (r_4,D_0).
$$

The first block has rows $(1,0)$ and $(1,1)$ because both $\sigma_0$ and $\sigma_5$ meet $p$. The next three are identities. The fourth exit is now intermediate. Its private link to $r_5$ survives when realization uses $z_4$ there. The height reaches five and the shell closes. The core forest is $\{X,Z,V,B,F,E,L\}$. All further changes can use direct records. The sources $\sigma_g,\sigma_i$ and the column pairs $(W_0,N_0),(V_1,X_0),(U_1,Y_0),(Z_1,Z_0)$ give four more identity blocks and complete the second gain.

## Scope of the checks

The [general restart bound](../GMP/Panels/FutureRestart.lean#L63) and [batch outcome](../GMP/Panels/Schedule/Outcome.lean#L40) are proved in Lean. The graph-specific results in `GMP.Nineteen.Revisit` establish feasibility, distances and the obstruction from the number of changes inside the specified shell. [`RestartPivots`](../Tests/RestartPivots.lean) takes the two lists of fundamental paths, insertion regions, levels, terminals and proposed columns as input. It computes the [insertions](../Tests/RestartPivots.lean#L90) and [successive pivot blocks](../Tests/RestartPivots.lean#L191), checks [the changed contact and correction](../Tests/RestartPivots.lean#L201), and proves [failure of all 37 remaining records](../Tests/RestartPivots.lean#L224) and [four identities on the fresh table](../Tests/RestartPivots.lean#L255).

[`RestartPaths`](../Tests/RestartPaths.lean) derives the two path lists from the endpoints. It links the [slot names](../Tests/RestartPaths.lean#L100) to edge occurrences and characterizes the [permitted tree edges](../Tests/RestartPaths.lean#L114). Each vertex has a [unique simple path](../Tests/RestartPaths.lean#L274) to the added root. [The path certificate](../Tests/RestartPaths.lean#L282) identifies the ordered path between the ends of every unselected edge. The resulting [initial contact bit](../Tests/RestartPaths.lean#L322) equals the indicator of separation by the corresponding cut.

[`RestartSweep`](../Tests/RestartSweep.lean) uses the supplied scan lists to test [every eligible contact](../Tests/RestartSweep.lean#L60) on the indicated dates. It verifies the two insertions, the [fresh hit at date seven](../Tests/RestartSweep.lean#L76), the [alternating arms](../Tests/RestartSweep.lean#L137) and the [levels for the pending and unseen positions](../Tests/RestartSweep.lean#L150).

[`RestartTerminals`](../Tests/RestartTerminals.lean) evaluates the [binary Pfaffians](../Tests/RestartTerminals.lean#L96) after each possible deletion. The three supports are $\{A_1\}$, $\{D_0\}$ and $\{F_0,B_0,\xi\}$. [Keeping the correct level and a surviving representative](../Tests/RestartTerminals.lean#L126) gives $A_1,D_0,\xi$ respectively. In the last case the representative $A_0+F_0$ must retain $A_0$ to read the contact with $G_1$. For the second choice of witness, [`RestartThrough`](../Tests/RestartThrough.lean) checks [all eight blocks](../Tests/RestartThrough.lean#L67) and the residual corrections.

The independent Python checker reconstructs the search, verifies the shell, evaluates the cofactors and tests the displayed chains. It does not execute the general numerical search for witnesses.

