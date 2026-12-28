# What a change of tree costs

The paper gives the geometric argument in “Tour coordinates”, the history construction in “Searching for a crossing” and a faster reader in the near range. This guide follows the arrays that implement each step. The displayed numerical charges count fixed records, as in the intermediate proofs. The [scalar expansion](../GMP/Execution/Scalar.lean#L129) visits every field of each accessed record separately. All record widths used below are fixed. Here $n,m$ are the reduced counts and $w=\lceil\log_2(2n)\rceil$.

## The initial chart and the first order

A board contains the raw graph and a selection mask. The [search initialization](../GMP/Time/Search/Boot.lean#L30) pays for the [chart construction](../GMP/Tree.lean#L32). It makes an adjacency table, allocates the search arrays, runs a depth-first traversal for $2n+4m$ iterations and fills the remaining rows. The [sorted chart theorem](../GMP/Tree/Sorted.lean#L174) gives the board back with the chart and charges at most $52+57n+224m$. The [basis identification](../GMP/Panels/Schedule/Ranks.lean#L33) connects this chart to the completion used by the search. Mathematical trees, roots and permutations witness correctness. None of them enters the program as auxiliary input.

Keep one stationary token per vertex including the extra root, and two tokens per physical edge including each completion edge. The number is

$$
L=(n+1)+2(2m+n)=3n+4m+1.
$$

[Each token](../GMP/Tour/Setup.lean#L56) has a permanent number. The [home vertex](../GMP/Tour/Input.lean#L49) and [partner](../GMP/Tour/Input.lean#L59) are read in at most 13 and 16 operations respectively. The partner fixes a stationary token and exchanges the two ends of a tree edge. The [first traversal](../GMP/Tour/Initial.lean#L105) constructs the vertex rotations, starts at the successor of the distinguished root token and writes ranks, with the distinguished token last. The [tour cost](../GMP/Tour/Setup.lean#L64) is at most $100+174n+232m$. The [capacity estimate](../GMP/Tour/History/Width.lean#L45) already suffices with $5w$ bits. The [installed history](../GMP/Panels/Schedule/Ranks.lean#L85) also pays for computing a depth $d=32w$ and creating an empty history, giving $118+183n+232m$.

The schedule also keeps separate copies of the initial chart and the rank array. [Their copy loops](../GMP/Panels/Schedule/Ranks.lean#L210) contribute at most $12+8N+8L$ for a chart of capacity $N$. The [full setup](../GMP/Panels/Schedule/Ranks.lean#L286) includes the exposure index and absorbs these terms in $O(mw)$.

The [coordinate identity](../GMP/Tour/Cuts.lean#L84) uses the two traversal ranks $a,b$ of a tree edge and the stationary ranks $x,y$ of a chord. The bit is

$$
[a<x]+[a<y]+[b<x]+[b<y] \pmod 2.
$$

The [probe](../GMP/Tour/Probe.lean#L58) pays for four rank lookups, four comparisons with their branches, three field additions and the intermediate assignments. With rank price $c$ its cost is at most $22+4c$. Converting the two physical edge names to four token names takes a further [18 operations](../GMP/Tour/Access.lean#L48), including the two assignments.

## Simultaneous exchanges

Suppose $q$ physical edge statuses change. The [successor rule](../GMP/Tour/Transition.lean#L46) swaps the successors of two tokens for each changed edge. The ends of distinct changed edges have distinct token names even when their graph endpoints coincide. The postcondition requires the final tree to span. No condition on the order of the individual changes is needed.

* [Forming token names](../GMP/Tour/Edits.lean#L50) costs at most $5+17q$. [Locating their ranks](../GMP/Tour/Locate.lean#L77) costs at most $5+q(2c+11)$.
* The $k=2q+1$ [cut keys](../GMP/Tour/Swaps.lean#L57) are zero and one plus each affected rank. The root marker has the last rank and remains fixed, so each key is strictly below $L$. [A partner lookup](../GMP/Tour/Swaps.lean#L67) uses the parity of the cut label.
* [Stable binary passes](../GMP/Tour/Sort.lean#L134) order the cuts. An inverse array maps each original label to its sorted position. [Following the pieces](../GMP/Tour/Run.lean#L102) costs one iteration per piece, with all operations to find and read its successor charged to that iteration. Prefix sums give the target starts. [The two directed lists](../GMP/Tour/Axis.lean#L24) are built by sorting again in the respective coordinates.

The [exchange theorem](../GMP/Tour/Exchange.lean#L124) gives the bound $46+139k+d(126+144k)$ for the work after locating the ranks. Including the first two steps and their assignments, the [movement program](../GMP/Tour/Update.lean#L76) has [bound](../GMP/Tour/Update.lean#L41)

$$
58+17q+q(2c+11)+139k+d(126+144k).
$$

The case $q=0$ yields one identity piece and has a positive charge.

## Composition and repeated starts

A [tile](../GMP/Tour/Tables.lean#L19) is a triple of source start, target start and length. Two owned arrays of tiles form an atlas, with one array for each direction. A source rank $x$ uses the last tile whose source start $u$ does not exceed $x$. If the target start is $v$, the image is $v+(x-u)$. The [binary search](../GMP/Tour/Search.lean#L106) finds this last position even with ties. The [translation](../GMP/Tour/Read.lean#L82) takes at most $11+12d$ on lists of length at most $2^d$.

For two consecutive atlases with $u,v$ forward entries, [one scan](../GMP/Tour/Join.lean#L17) obtains the combined breaks. Each boundary of the first list is followed forwards through the second map. Each boundary of the second list is carried back through the first map. [All marks](../GMP/Tour/Arrange.lean#L31) remain represented after sorting. Duplicate starts merely give some empty pieces. Thus the new list has exactly $s=u+v$ entries, including coincidences. The [composition theorem](../GMP/Tour/Compose.lean#L88) gives the bound $34+91s+d(84+96s)$.

## Who owns a history entry

At date $t$ the [history directory](../GMP/Tour/History/Prefix.lean#L21) is an array of $t(d+1)$ atlases. The [address](../GMP/Tour/History/Prefix.lean#L16) of column $i$ of row $s$ is $(s-1)(d+1)+i$. An [entry](../GMP/Tour/History/Prefix.lean#L18) is required when $2^i$ divides $s$ and then describes the interval from $s-2^i$ to $s$. Each occupied atlas contains two array references. [A read-only expression](../GMP/Execution/ScalarTerm.lean#L18) may inspect a length or a scalar entry of an available array. An owned atlas cannot be duplicated by such a load.

[Borrowing](../GMP/Tour/History/Memory.lean#L32) an atlas first [creates two empty arrays](../GMP/Tour/History/Memory.lean#L22). It exchanges them with the selected atlas, executes the reader, and puts the atlas back. [The restore proof](../GMP/Tour/History/Memory.lean#L71) covers even an invalid index. The [checked routine](../GMP/Tour/History/Memory.lean#L85) requires the reader to return both the directory and the borrowed atlas. The temporary hole prevents the reader from reaching the same atlas through a second mutable reference.

For a valid index the [overhead](../GMP/Tour/History/Memory.lean#L78) is 23 fixed-record events. The empty pair costs eight, the assignment and opening exchange cost six, closing costs six, and the three surrounding assignments give 23. In scalar syntax the [format](../GMP/Execution/Records.lean#L86) has two reference leaves. Each successful exchange has two loads and two stores of these leaves, along with a length read, comparison and guard. The [scalar count](../Tests/Borrow.lean#L92) gives 27 events on a hit and 19 on a missed index, independent of the lengths of the two tile lists. The [identification with the historical reader](../Tests/Borrow.lean#L45) applies to any subroutine returning ownership of its inputs. A [single crossing](../GMP/Tour/History/Contact.lean#L59) also pays for choosing a direction and translating the rank, for a total of at most $35+12d$ in the record convention. [Joining two intervals](../GMP/Tour/History/Contact.lean#L76) first borrows both atlases, adding 46 to the record cost of composition.

## Paying for every completed interval

Let $Q$ bound the number of forward tiles at a single update. At [a carry](../GMP/Tour/History/CarryProof.lean#L18) into column $i+1$ the two halves together contain at most $2^{i+1}Q$ tiles. The algorithm appends a cell even when there is no carry. [The address calculation, control and append](../GMP/Tour/History/Carry.lean#L100) all contribute. Write

$$
r=Q(91+96d),\qquad
\Phi(t)=\sum_{i=0}^{d-1}(t\bmod 2^{i+1})r.
$$

The [credit](../GMP/Tour/History/Credit.lean#L16) is a quantity in the proof. At each column [the remainder](../GMP/Tour/History/Credit.lean#L37) either increases by one or resets, releasing the accumulated cost of a composition. Including the loop overhead, [one column](../GMP/Tour/History/CarryProof.lean#L59) costs at most $113+84d+r$ after adding the change in credit. The [append bound](../GMP/Tour/History/Append.lean#L57) covers the whole row and the cost of producing its individual change. The initial credit is zero and the last credit is nonnegative. The inequalities telescope even for a batch ending in the middle of a carry cycle.

The list of changed edge identifiers needed again for future thresholds is [copied explicitly](../GMP/Queries/Tracks/Commit.lean#L49) at cost $5+8q$. [The commit](../GMP/Queries/Tracks/Commit.lean#L76) charges this copy and its assignment. For a current length $\ell$ and a batch cap $b$, set [the width](../GMP/Press/Calendar.lean#L19) $u=\ell$ under rule S and $u=2b\ell$ under rule T. The [change bound](../GMP/Press/Calendar.lean#L44) gives $q\le32u$, so [the choice](../GMP/Press/Calendar.lean#L51) $Q=64u+1$ suffices. [The capacity calculation](../GMP/Queries/Tracks/Credit.lean#L62) and [the batch limits](../GMP/Press/Calendar.lean#L32) keep $tQ\le2^d$. The [price](../GMP/Queries/Tracks/Credit.lean#L32) per update is amortized $O(uw^2)$. The [history transition](../GMP/Evolution/Change.lean#L30) carries the same potential inequality into the [intermediate](../GMP/Mid/NewDate.lean#L84), [third](../GMP/Third/Motion.lean#L55) and [near](../GMP/Rotate/Motion.lean#L58) procedures.

## Reading old and current ranks

The loop [computing the initial interval width](../GMP/Tour/History/Route.lean#L59) takes $1+3d$ events. Put $T=8+3d+(d+1)(58+12d)$ as in [the travel bound](../GMP/Tour/History/Backward.lean#L19). [A lookup](../GMP/Tour/History/Snapshot.lean#L42) first reads the permanent rank and then follows completed intervals for the binary expansion of the chosen prefix, at cost at most $T+3$. [Translation between two dates](../GMP/Tour/History/Snapshot.lean#L57) runs one prefix backwards to date zero and the second forwards. It costs at most $2T+1$.

The near range needs constant-time reads at the current date. [Gathering](../GMP/Quick/Combine.lean#L23) starts with an identity piece and [splices](../GMP/Quick/Merge.lean#L23) the dyadic maps into the current prefix in chronological order. Its table has at most $tQ+1$ tiles. The [extra bit](../GMP/Quick/Route.lean#L37) allows one more entry even if $tQ=2^d$.

The [predecessor directory](../GMP/Quick/Index.lean#L45) stores the largest index seen at each digit comparison. [Loading](../GMP/Quick/Load.lean#L56) uses 96 digits of radix $R=2^{1+\lfloor w/8\rfloor}$. [The strict query](../GMP/Quick/Pick.lean#L26) at $x+1$ finds the last start at most $x$. The key bound includes this successor. [The returned rank](../GMP/Quick/Score.lean#L28) is the one certified by the snapshot. The [uniform reader theorem](../GMP/Quick/Fast.lean#L41) gives constant price per lookup and setup cost $O((w+1)^2 R(tQ+1))$. It also returns the old history for later updates.
