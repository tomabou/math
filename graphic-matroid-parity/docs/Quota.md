# Why the third range takes the smaller of two caps

In Section 15 a table is rebuilt as soon as it produces $b$ successful gains. The third range uses two constraints. At length $\ell$ put

$$
x=\max\{t\in\mathbb N:t^{160}\ell^{64}\le n^{63}\},\qquad
y=\lfloor n/\ell^2\rfloor,\qquad b=\min(x,y).
$$

The first constraint gives $n^{1/64}\ell b^{5/2}\le n$. The second pays for $O(b\ell^2 w)$ work in preparing contacts. The following graph reaches a length where $y<x$.

## A change of five labels

Use a star with six leaves numbered 1 to 6. Pair $j$ has one spoke to leaf $j$ and another to leaf $j+1$. The order of the labels in the input is $2,4,1,3,5$. Each occurrence of a spoke is a separate edge. Choosing consecutive numbers produces parallel edges and hence a cycle. All other choices with disjoint leaf sets give forests.

| Scan | Chosen numbers | Mask in input order | Covered leaves |
| --- | --- | --- | --- |
| Increasing input label | $2,4$ | `11000` | $2,3,4,5$ |
| Decreasing input label | $5,3,1$ | `00111` | $1,2,3,4,5,6$ |

In copy $a=0,1,2,3$, write spoke $i$ as $(7a,7a+i)$, with the center first. List the two spokes of pair $j$ in order $j,j+1$. Append $((28,29),(28,30))$. This endpoint order fixes the exact parent-link counts in the two scans. The [array](../Tests/FourStars.lean#L19) has 31 vertices and 21 pairs. Each leaf that is shared between two pairs has two parallel copies of the incident edge. All pairs survive simplification.

The [initial reverse scan](../Tests/FourStars.lean#L351) in Algorithm 1 marks 13 of the 21 labels. The size test cannot certify this mask because $21>13$ and $31>2\cdot13+2$. The [increasing pass](../Tests/FourStars.lean#L335) starts the search with nine pairs.

Write $J_r$ for the set using the odd numbers on the first $r$ stars, the even numbers on the others, and the last pair. [Each is feasible](../Tests/FourStars.lean#L126) and has [size $9+r$](../Tests/FourStars.lean#L138). A gain on a star requires taking three pairs. To cover the six leaves, the pair at leaf 1 is forced, then the one at leaf 3, then the one at leaf 5. This proves [uniqueness of the optimum](../Tests/FourStars.lean#L157). For any feasible $T$, a positive gain of $a$ over $J_r$ requires replacing the two even pairs by all three odd pairs on at least $a$ stars. Thus

$$
5 |T|\le 5|J_r| + |T\mathbin{\triangle}J_r|.
$$

The proof of [this inequality](../Tests/FourStars.lean#L108) sums the required deletions before converting to symmetric difference. Each step from $J_r$ to $J_{r+1}$ for $0\le r<4$ [attains the bound](../Tests/FourStars.lean#L187). Any single gain at distance five changes exactly one of the remaining stars. The stars may be switched in any order.

## Cost in the fixed-record analysis

[The two short phases](../Tests/Quota.lean#L17) have lengths three and five. The [same three tests](../Tests/Quota.lean#L38) select the third range both times. The last test uses $5^{50}<31^{24}$ raised to the fortieth power. [The quota predicate](../Tests/Quota.lean#L65) succeeds exactly for $t\le 2$. The [bisection](../Tests/Quota.lean#L71) tries $16,8,4,2,3$.

| $\ell$ | $x$ | $y$ | Actual $b$ | $b\ell^2$ | Outcome |
| --- | --- | --- | --- | --- | --- |
| 3 | 2 | 3 | [2](../Tests/Quota.lean#L117) | 18 | No gain |
| 5 | 2 | 1 | [1](../Tests/Quota.lean#L122) | 25 | Four full tables followed by a miss |

The [strict inequality](../Tests/Quota.lean#L106) shows why the second constraint matters. The first cap alone would give $2\cdot5^2=50>31$.

[Configuration](../Tests/Quota.lean#L83) once per length costs $118+391+4=513$. The threshold tests and branches account for $17+25+73+3=118$. Bisection costs $3+5(66+10)+8=391$. With the fuel, length and three connecting assignments the [phase](../Tests/Quota.lean#L128) pays 522 before entering the loop. Each [table call](../Tests/Quota.lean#L136) adds nine to the cost of its backend, eight to compute the cap and one for the connecting assignment. This identity holds for every backend. It leaves [the table's own cost](Timing.md) to be paid separately.

## Following an execution on the original graph

The [compressed input](../Tests/QuotaRaw.lean#L43) has the very same endpoint array. After the initial scan the algorithm takes these steps.

1. [No length-three improvement](../Tests/QuotaRun.lean#L135) is possible. The first table and its fresh probe both miss.
2. For length five, let $I$ be the current set after $r$ gains. It is a tight change from the initial set $J_0$. The extra path pair is [still present](../Tests/QuotaRun.lean#L37), since otherwise inserting it would give a gain of length one. The sets $J_0$ and $J_4$ differ on all twenty remaining labels. Hence
   $|I\mathbin{\triangle}J_4|=20-|J_0\mathbin{\triangle}I|=5(4-r)$.
   The [remaining change](../Tests/QuotaRun.lean#L57) to the optimum is tight. If $r<4$, a table with no gain would bound every further tight change by zero, which is impossible. [Each of these four tables fills](../Tests/QuotaRun.lean#L81).
3. At $r=4$ the optimum has been reached. The [next table and its probe](../Tests/QuotaRun.lean#L108) both miss. The [unrestricted search](../Tests/QuotaRun.lean#L156) then stops the algorithm.

Let $H$ denote the sum of the [nine call costs](../Tests/QuotaTally.lean#L30) on the actual boards, with the quota adjustment counted separately. Six calls build and use tables, two are fresh probes, and one is the last search. The partial searches and the fresh probes use $1+2+5\cdot2+3$ rounds. The last search uses $\lfloor31/2\rfloor=15$, giving 31 rounds in all. The fuel value 16 limits the number of iterations of the outer loop.

| Work in the continuation | Fixed-record operations |
| --- | ---: |
| [Simplification](../Tests/QuotaTally.lean#L14) | 14826 |
| Restoration, conversions, empty-input test and assignments | 652 |
| [Increasing greedy scan](../Tests/QuotaTally.lean#L24) | 2739 |
| Configuration and cap adjustment | $2\cdot513+6\cdot9=1080$ |
| Other control outside the nine calls | $87+2\cdot9+4\cdot5+2\cdot7+6+3=148$ |
| Six table calls before adjustment, two probes and final search | $H$ |
| **Total** | $B=19445+H$ |

The [driver identity](../Tests/QuotaCost.lean#L65) counts 1228 operations outside the greedy pass and the nine calls. [The original-input identity](../Tests/QuotaRaw.lean#L90) includes 15478 outside the driver. The [initial reverse scan and handoff](../Tests/QuotaPrefix.lean#L12) use 3094 **scalar** operations. If $\rho$ bounds the scalar expansion of each fixed record in the continuation, the scalar length of the run satisfies

$$
3094+B\le T\le 3094+\rho B.
$$

The [nine results in order](../Tests/QuotaRun.lean#L173) are stated at the level of fixed records. [The all-input procedure](../Tests/QuotaScalar.lean#L64) and [this specialization](../Tests/QuotaTally.lean#L45) return the mask and charge the operations of one execution. No tie-breaking order is assumed in proving the four successes. The proof leaves the nine costs in $H$ symbolic.

## The two scans in each round

The nine calls in [execution order](../Tests/QuotaRounds.lean#L91) request
$1,2,2,2,2,2,2,3,15$ rounds. The first table uses one round. Its probe and all five subsequent tables use two each. The second probe uses three rounds, and the last call uses fifteen. A contact between different trees in Join would stop the search immediately. Each call returns a miss from its synchronized search, including the four tables whose later sweeps find an improvement.

The [induction over a miss](../Tests/QuotaRounds.lean#L35) recovers every Grow and Join, including empty scans. In addition to their returned costs, a full run of $k$ rounds pays $5k+1$ for assignments and control. Thus the nine loops pay $5\cdot31+9=164$ outside the two scans. Equal calls in the list are counted separately.

Write $S$ for the [nine costs](../Tests/QuotaLedger.lean#L122) of initialization, the loop including both scans, tag conversion and release. Write $P$ for the [six snapshots and third-range batch computations](../Tests/QuotaLedger.lean#L116). The costs beyond these two sums are as follows.

| Call | Number | Additional fixed-record operations each |
| --- | ---: | ---: |
| [Table](../Tests/QuotaLedger.lean#L95) | 6 | $18+6+677+6=707$ |
| [Fresh check](../Tests/QuotaLedger.lean#L51) | 2 | $16+5=21$ |
| [Final search](../Tests/QuotaLedger.lean#L55) | 1 | $16+4=20$ |

Each table [copies the 84 endpoints](../Tests/QuotaLedger.lean#L79) at a cost of $5+8\cdot84=677$. The [sum over the calls](../Tests/QuotaLedger.lean#L127) is therefore

$$
H=6\cdot707+2\cdot21+20+S+P=4304+S+P.
$$

[The combined theorem](../Tests/QuotaLedger.lean#L163) gives $B=23749+S+P$ and the bounds on $T$ for the same returned mask and event sequence. The decomposition describes the fixed-record program before scalar expansion. Neither $S$ nor $P$ is evaluated numerically.

## Families with different cap sizes

For odd $z\ge 3$ put $n=z^{32}$ and $\ell=z^{14}$. These values lie in the third range. The [integer tests and the cap](../Tests/QuotaPowers.lean#L8) give $x=z^7$ and $y=z^4$, since $(z^7)^{160}\ell^{64}=n^{63}$ and $z^4\ell^2=n$. Thus $x/y=z^3$ is unbounded. This calculation concerns the policy at given parameters. The four-star input above shows that the difference can arise during a run.

## Checking the cost against successful changes

The caps provide a bound per table. For a separate check let $t_i$ be [the number of successes at length $i$](../GMP/Time/Trace.lean#L102) and $d_i$ the deficit at entry. The [trace inequalities](../GMP/Time/Trace.lean#L23) give $t_i+d_{i+1}\le d_i$ and $i d_i\le n$ for $i\ge1$. They continue to hold at skipped lengths. Multiplying by $i^2$ and using $(i^2-(i-1)^2)d_i\le 2n$ yields

$$
\sum_{i=1}^r i^2t_i+r^2d_{r+1}\le 2nr.
$$

The [inductive proof](../Tests/ContactSum.lean#L19) retains the last term. Restricting the sum to [third-range lengths](../Tests/ContactSum.lean#L41) and taking $r=\lfloor n^{999/2000}\rfloor$ bounds the contribution of preparations charged at $O(i^2 w)$ per success by $O(nrw)$. It uses only progress and distance. On the [actual reduced run](../Tests/SquaredLengths.lean#L19), the gains are summed over the entries in the very report that supplies the answer mask and measured cost. The proof for the whole table also pays for setup and comparisons, including work on tables with no success.

## What the executable example measures

The optional [four-test version](Certified.md) can certify the decreasing mask by its spanning test. Run this in a built project.

~~~sh
lake env lean --run examples/Certified.lean 31 \
  0 2 0 3 0 4 0 5 0 1 0 2 0 3 0 4 0 5 0 6 \
  7 9 7 10 7 11 7 12 7 8 7 9 7 10 7 11 7 12 7 13 \
  14 16 14 17 14 18 14 19 14 15 14 16 14 17 14 18 14 19 14 20 \
  21 23 21 24 21 25 21 26 21 22 21 23 21 24 21 25 21 26 21 27 \
  28 29 28 30
~~~

~~~text
001110011100111001111 optimal 7997 3094+4903
~~~

Here $q=13$, $D=44$ and $D'=75$. The two scan formulae give $31+310+2016+429+308=3094$ and $18+310+3339+403+833=4903$ scalar events. The [second test](../Tests/FourStars.lean#L395) observes a spanning tree in each of the five components. [For every fixed cutoff and every continuation](../Tests/FourStars.lean#L415), this run consists of just these two stages. The length-five analysis above is for Algorithm 1 with its single size test.
