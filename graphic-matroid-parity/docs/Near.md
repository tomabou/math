# Reading the Lean proof of batches near the square root

The proposition *Shared search lists* concerns one batch after the synchronized search. Two features make the running time delicate. A batch may have many numerical states, and one search may visit many lists. Charging every row once per state, or doing even a binary search at every short-list visit, can lose a logarithmic factor in the final sum. The key separation is between the information that survives an augmentation and the information that depends on the current pivots.

## Entry points and notation

Start at [`GMP.main`](../GMP.lean#L70), follow [`GMP.uniform_solver`](../GMP.lean#L59) to [`GMP.combine`](../GMP/Solver/Combine.lean#L19), and look at the last two arguments in the proof, [`Sunrise.plain_program`](../GMP/Sunrise/Programs.lean#L19) and [`Sunrise.packed_program`](../GMP/Sunrise/Programs.lean#L21). Both invoke [`Sunrise.program`](../GMP/Sunrise/Finish.lean#L53). Its proof obtains the physical reader from [`Sunrise.supplies`](../GMP/Sunrise/Programs.lean#L15), constructs two search procedures with [`Horizon.supply`](../GMP/Horizon/Setup.lean#L302), and applies the cost estimate [`Sunset.invoice`](../GMP/Sunset/Invoice.lean#L225). In particular, the procedures and their constants are chosen before the graph dimensions are given. This guide uses names relative to `GMP`, `GMP.Near` and `GMP.Panels.FrozenChart`. The links point to declarations used in the proof of `GMP.main`.

Here $n,m$ are the reduced vertex and pair counts, $\ell=2k+1$ is the current length, and $w=\lceil\log_2(2n)\rceil$. By [`NearCost.cap_eq`](../GMP/NearCost/Price.lean#L50), the number of successful updates is capped at $b=\lfloor n/\ell^2\rfloor$. The definition [`Engine.Batch.b`](../GMP/Near/Engine/Batch.lean#L100) denotes the paper's $B=b+2$. The extra width in [`Near.width`](../GMP/Near/Interface.lean#L29) is a single unit, so that this function returns $w+1$. The implementation tests $B^{10000}\le w$. The lemma [`Sunrise.tiny_eq`](../GMP/Sunrise/Choice.lean#L55) identifies that test with the selected program in both orientations. [`Tiered.prepare_spec`](../GMP/Tiered/Setup.lean#L100) supplies both sets of rows and the sizes needed by the search procedures.

## Two consecutive sizes

The decision can change even at fixed quota one. Let $q=(3^{10000}-3)/2$, $x=2^q$ and $\ell=x+1$. At both $n=2x^2$ and $n+1$ we have $\ell^2\le n<n+1<2\ell^2$, and $\ell^{2000}>(n+1)^{999}$. Thus both use the fourth range and $B=3$. At $n$ the width is $2q+2$, one unit below $3^{10000}$. At $n+1$ it is $2q+3$, exactly the threshold.

[`NearSwitch.adjacent_at`](../Tests/NearSwitch.lean#L140) proves both outcomes for the same admissible odd length. The [configuration](../Tests/NearSwitch.lean#L93) costs $176+9w$ fixed-record operations and [the adapter](../Tests/NearSwitch.lean#L135) takes two operations on either side. The [separate scale computation](../Tests/NearSwitch.lean#L52) uses $78+9w+9s+3\lfloor s/32\rfloor$ for $s=1+\lceil\log_2 w\rceil$. None of these figures includes the subsequent generation of the tables.

## A phase that attains the bound

At both sizes let $t=2x-4$. Put one label on each consecutive pair of spokes within each of $t$ groups of $\ell+1$ spokes, with even positions before odd positions as numbered in the paper. A label uses its own occurrences of both edges. On the remaining $p+1$ spokes append the $p$ pairs sharing the first spoke, with $p=6$ and $7$ respectively. In the [Lean encoding](../Tests/NearGrouped.lean#L163), the positions start at zero. A clash of spokes produces a parallel-edge cycle, so a selection in a group is a matching on a path.

The [simplified instance](../Tests/NearGrouped.lean#L600) has the same endpoint array. The [reverse pass](../Tests/NearGrouped.lean#L621) attains the optimum $1+t(k+1)$ but fails the two cardinality tests. The increasing pass returns $1+tk$. Here $k=x/2$. Every unfinished group admits a [gain of length $2k+1$](../Tests/NearGrouped.lean#L655). Conversely an improvement of length at most $2k+1$ must [complete exactly one group](../Tests/NearGrouped.lean#L685), leaving the appended choice fixed. The proof uses [the path count](../Tests/NearPath.lean#L74).

The [earlier phases](../Tests/NearPhase.lean#L59) cannot change this starting set. At quota one, an underfilled table must have zero wins. If any group is unfinished the residual bound would exclude a known gain, a contradiction. Induction on the remaining deficit gives [the actual sequence of $t$ full calls](../Tests/NearBatches.lean#L98), then one empty call and a failed probe. The [bill list is unique](../Tests/NearCalls.lean#L29). The [whole short loop](../Tests/NearPhase.lean#L81) contains this phase, including its cost.

Let $T_1,\ldots,T_t$ be the adapted fixed-record table costs, $T_0$ the final empty table cost, and $P$ the failed probe cost. The [exact phase cost](../Tests/NearRun.lean#L104) is

$$
  \sum_{i=1}^t T_i + T_0 + P + 5t + 192 + 9w .
$$

A returning full call costs five extra operations. The last call and probe require seven more operations, the length and fuel computations and their surrounding bindings cost nine, and the [configuration](../Tests/NearSwitch.lean#L93) costs $176+9w$. The [two-size theorem](../Tests/NearRun.lean#L79) uses a single general solver. It gives a sharp count of full calls at this length. The unknown table bills remain the actual calls' costs, so the identity supplies no matching lower bound for total time.

## Why a third point suffices

A query compares one or two columns with a row. In the orientation with tree rows, the row supplies two points and the query supplies a sum of paths. Reversing the orientation raises the question of how many points a query may need. Equations P1 and P3 limit the freedom in the third point.

For P1, read [`direct_transfer`](../GMP/Common/Direct.lean#L19), [`slab`](../GMP/Common/Bundle.lean#L42) and [`invert`](../GMP/Common/Inverse.lean#L38) together. Following the name of a difference through an auxiliary insertion either stays in the same direct part of a shell at the same level or leaves through the split pair. The sum of the labels up to the first departure telescopes. Its only possible second name belongs to the shell boundary. Invertibility holds on the formal scan positions, so it also holds after applying their external representations. [`proposed_ok`](../GMP/Common/Truth.lean#L45) packages the change of basis. When realizing a chosen exit, the old order is still available. [`Panels.Commit.trial_read`](../GMP/Recover/Payment.lean#L37) implements the inverse with three sequential contacts. The zero copy adjusts the sum of the coefficients to one, preserving the private link.

For P3, [`Bag.one_high`](../GMP/Common/SingleHigh.lean#L56) uses reachability from the center to limit a pair to one high exit. [`Bag.joint_column`](../GMP/Common/Three.lean#L54) treats the two-column case after the private cases have been separated. A second name that needs a dictionary entry at rectangle $i$ comes from a shell $K$ with $p_K+\ell-i=D_K$. By [`MarkerAt.gap`](../GMP/Common/Owner.lean#L49), $p_K\le i-2$. The terminal must lie inside $K$. Strictly decreasing dates and nondecreasing initial levels along an ancestor chain make these intervals disjoint at fixed $i$ after identifying equal ones. [`Markers.answer_spec`](../GMP/Near/Markers/Sorted.lean#L165) verifies the test on the ordered intervals.

Permission shrinks. [`Bag.new_candidate`](../GMP/Common/Demand.lean#L49) and [`Bag.step_crossed`](../GMP/Common/Demand.lean#L56) show why a fresh demand has to cross the level of an actual selected slot. The two slots per update give at most $2b$ dictionary entries over the whole batch at this rectangle. At the point of use, [`EntryList.command`](../GMP/Near/Registry/Dispatch.lean#L160) combines [`EntryList.joint`](../GMP/Near/Registry/Dispatch.lean#L62), the mathematical bound, with [`EntryList.existsIn`](../GMP/Near/Registry/Extension.lean#L80), the guarantee that the recorded dictionary contains the needed name. [`InitialRank.compute_ok`](../GMP/Near/Third/Agreement.lean#L426) verifies the resulting query, including repeated names and empty slots.

## Exact entries and aggregate tests

For a single contact the correction is the bilinear form $A[y,Q]A[P,Q]^{-1}A[P,x]$ on the old pivots. The four interval terms on each side can need two more terms for the exceptional contacts of a shell. [`Replay.Captured.total`](../GMP/Near/Replay/Read.lean#L221) identifies the sum of at most $6\cdot6$ entries with the required change. [`Replay.individual_spec`](../GMP/Near/Replay/Individual.lean#L189) includes the time to locate the terms. This operation is available for the trial contacts above.

For an eligible ordinary row there are no exceptional row terms. Fix its four intervals. [`InitialRank.Agreement`](../GMP/Near/Third/Agreement.lean#L327) puts the first two points in the bit $\alpha$ and the third point in the correction. The code compares four row ranks with eight opposing ranks. In the reversed test, $[u<r]=1+[r<u+1]$ over the binary field handles equality too. An even tuple cancels the constant terms. [`Replay.Sent.score`](../GMP/Near/Replay/Menu.lean#L146) and [`Itinerary.Tape.score`](../GMP/Near/Pivots/Score.lean#L297) identify the aggregate bit with the required contact on the permitted domain. Thus P5 has the form $Q_i=a_i+d_{C(i)}$ where $a_i=\alpha_i$. A pair of rows in one cell satisfies $Q_i+Q_j=a_i+a_j$. This identity will allow a local index to persist across changes to $d$.

## Sharing the lists

Read [`Near.Answer`](../GMP/Near/Interface.lean#L102) first. Every row in the requested rectangle must occur below at least one returned node. Every row below a returned node must belong to the rectangle. On ordinary nodes the returned bit must equal $\alpha$ for every such row. Small nodes leave the bit computation to their own search procedure. Coverage permits overlaps.

The first partition gives a row $O(w)$ explicit registrations. A second explicit copy of that construction for each registration would cost $O(mw^2)$. In the second partition whole regions can be shared. A region is a cluster with at most one descendant removed. Its boundary has at most four vertices. Together with the distinguished vertex this gives five positions in a type, hence at most 32 types. [`Typed.label_cast`](../GMP/Near/Typed/Signature.lean#L88) verifies the transfer between regions. [`Typed.cover`](../GMP/Near/Typed/Routes.lean#L99) supplies the path from the relevant type in a bottom region. [`Typed.Model.arc_ok`](../GMP/Near/Typed/Layout.lean#L34) proves strict descent in the actual array of binary unions, including the reversed orientation.

Put $D=2^{1+\lfloor(1+\lceil\log_2 w\rceil)/32\rfloor}$ and $G=B^{120}D^4$. The aligned jumps have a fixed number of scales because [`Scale.fits`](../GMP/Near/Scale/Jump.lean#L29) proves that $D^{36}$ covers all contraction rounds. The phrase “locating all terminals together” refers to [`Cascade.Trace.query_spec`](../GMP/Near/Cascade/Query.lean#L47). Transferring locations along the first search path costs $O(w)$ for the entire family of second searches.

Write $Z$ for registrations and $N$ for the number of union records before copies. [`Partition.StoredBoth.slots`](../GMP/Near/Partition/Volume.lean#L65) gives $Z=O(mw)$ and [`Partition.StoredBoth.volume`](../GMP/Near/Partition/Budget.lean#L31) gives $N=O((\ell+mw/G)D^2)$ after applying the source sizes. [`Partition.StoredBoth.bill_bound`](../GMP/Near/Partition/Budget.lean#L52) also charges for producing the arrays.

## Ordinary nodes and their credits

A failed recursive exploration beyond an immediate test establishes a new persistent fact. The remaining members all have one color, or the node is empty. [`Union.Stored.miss`](../GMP/Near/Union/Credit.lean#L52) proves that recording this fact strictly decreases credit. Deletion and color coalescence preserve the assertion. The successful calls of one query follow one path. This explains Q2, $O(z+q+pd)$ for $z$ records, $q$ requests, $p$ successes and depth $d$ when list inspections have unit price. A search stops at its first success. The multiplicity of its starting nodes therefore enters $q$ only.

Inside an ordinary list, split each of four orders into at most $p=B^{20}$ parts. A cut can split only one part per axis. Keep marked registrations as singletons, and handle unmarked bins by a single comparison pattern each. [`Bins.Sizes.linear_work`](../GMP/Near/Bins/P7.lean#L41) proves the P7 estimate for the actual references. The exponent $99=1+17+1+4\cdot20$ pays for states, query codes, a scan of cuts and fourfold bins respectively. Split parts contribute $O(ZB^{20}/p)=O(Z)$ beyond this term. [`Scale.graph_charge`](../GMP/Near/Scale/Volume.lean#L30) absorbs the sampled contribution to $NB^{99}$ because $D^2B^{99}\le G$.

The lazy color procedure works both inside a bin and on a list of references to bins. Two cursors certify an empty prefix and a longer prefix that is empty or monochromatic. [`Prefix.ordinary_bound`](../GMP/Near/Prefix/Ordinary.lean#L62) composes the two searches. [`Bins.query_spec`](../GMP/Near/Bins/Query.lean#L75) states the result and the bound on time plus the remaining credit. The proof can therefore reuse the same bin across several lists.

## Small lists in the ordinary branch

Each list maintains a local refinement of global colors. A stale hit deletes one registration. The first forbidden hit determines a local exclusion for that visit. Each further forbidden hit merges two local classes. [`Color.Engine.query_spec`](../GMP/Near/Color/Service.lean#L429) uses the decreases in the stored account to pay for retries. Moving the smaller historical class makes its size at least double. A registration in a list of size $O(G)$ moves $O(\log(2G))$ times.

The current-tour predicate $P_i$ is allowed to give surplus positives. [`Vista.provisional`](../GMP/Near/Vista/Transfer.lean#L155) proves $Q_i=1\Rightarrow P_i=1$ and the converse on its active domain. [`Vista.active_now`](../GMP/Near/Vista/Transfer.lean#L177) puts eligible ordinary rows in that domain. A row outside the frozen pending set or in the shell of an enabled column automatically passes the provisional test. To freeze the pending set at date $t$, test for stamp zero or $t+2$. A deletion writes $t+2$, preserving this flag until the date advances. See [`Direct.Stamp.Same.erase`](../GMP/Direct/Guard.lean#L54) and [`Direct.Stamp.Fits.next`](../GMP/Direct/Stamp.lean#L82). This saves a full scan at each date.

Unmarked dyadic products stay inside a correction cell. A fifth-axis tree stores up to two representatives per node, of distinct local colors when possible. If an allowed edge joining the two child summaries has unequal $a$ bits, one endpoint has $Q=1$ and passes the provisional test. Otherwise an induction gives constant $a$, hence constant $Q$, among allowed survivors in each unmarked product. A search among the root representatives of the listed products now suffices. [`Reps.Inference.miss`](../GMP/Near/Reps/Miss.lean#L117) is the joint failure certificate.

The edge index persists across dates. The root index uses current coordinates. The dimensions are [`Filter.edgeSize`](../GMP/Near/Filter/Inference.lean#L16) and [`Filter.repSize`](../GMP/Near/Filter/Inference.lean#L26) with [`Vista.channels`](../GMP/Near/Vista/Pack.lean#L25), giving 68 and 167 comparisons. The odd stored ranks and even threshold ranks ensure that dyadic sibling products cover every record, including thresholds before the first and after the last value. [`Geo.uniform`](../GMP/Near/Geo/Boxes.lean#L66) proves constant comparison outcomes on each product. [`Tour.Quick.rank_correct`](../GMP/Quick/Score.lean#L28) supplies current ranks and [`Tour.Quick.fund`](../GMP/Quick/Fund.lean#L36) bounds the work to maintain them.

## Packed small lists

For $B^{10000}\le w$ the list bound $G=O(w^{0.137})$ makes universal generation affordable. [`Micro.Index.rank`](../GMP/Near/Micro/Rank.lean#L49) recovers a strict rank using two lookups. Keep the highest differing bit of each adjacent pair of distinct sorted keys. This compression preserves the order of the stored keys. A new threshold can land on the wrong side of a neighbor. [`Micro.Index.adjust`](../GMP/Near/Micro/Rank.lean#L11) uses the full neighboring keys to move the compressed threshold to the correct end of the affected prefix interval. [`Micro.Pred.access_spec`](../GMP/Near/Micro/Pred.lean#L80) implements the lookups with the tables generated by [`Short.tables_spec`](../GMP/Near/Short/Universal.lean#L29). The state of a list consists of four ranks and a local color per slot. With $A=O(G)$ slots, $K=O(B)$ cuts per axis and radix $r=A+K+2$, the response table has exactly

$$
r^{5A+4K+33} 2^{2(K+1)^4}
$$

entries by [`Tiny.capacity_eq`](../GMP/Near/Tiny/Size.lean#L16). The query specification [`Tiny.Built.correct`](../GMP/Near/Tiny/Verdict.lean#L32) includes the next states needed after a stale or forbidden hit. [`Tiny.generate_spec`](../GMP/Near/Tiny/Reply.lean#L51) charges the construction, and [`Tiny.loop_spec`](../GMP/Near/Tiny/Loop.lean#L46) pays for the sequence of attempts. [`Scale.radix_bound`](../GMP/Near/Scale/Period.lean#L31) bounds $r^6$ by a constant times $w$. [`Scale.estimates`](../GMP/Near/Scale/Universal.lean#L44) then bounds the total table work by $O(n)$, including the work per generated entry. The computation uses scalar arithmetic and table lookups. Lookup and generation are both part of the checked procedure.

### An explicit bound on the local tables

The [two multipliers](../Tests/NearSwitch.lean#L17) for $A$ in the two orientations are 360 and 3,075,423,210. Both plus 98 are at most $2^{32}$. Thus $r\le 2^{32}G$ and $r^6\le 2^{226}w$. Since $2^{470}\le w$ throughout this branch,

$$
  (48r^4)^3 \le 2^{470} w^2 \le w^3 .
$$

It follows that $24r^4\le \lfloor w/2\rfloor$. [`LocalWidth.installed`](../Tests/LocalWidth.lean#L130) gives a [certificate](../Tests/LocalWidth.lean#L53) for the exact shape supplied to each orientation. The transition, chunk and predecessor tables each have at most $2^{\lfloor w/2\rfloor}$ entries. The certificate also covers intermediate words, place values, decoding and bounds on the individual fields of stored replies. These are the three local tables for one shape. The total number of lists and visits is charged separately.

## Counting a change of owner

A table cell in `Window.work` owns a record, with two shelves and several sparse arrays. [The concrete format](../Tests/Owner.lean) has 39 scalar fields. Each shelf accounts for 13 of them. Each sparse array within the record contributes three indices, and each dense array moves by its one index. On a valid key the program exchanges the record for a replacement, works on the extracted record, then puts it back with a second exchange. Each exchange uses a length read, a comparison, a guard, 39 reads and 39 writes. Together with two assignments the overhead is $2(3+2\cdot39)+2=164$ scalar operations. [`OwnerExample.price`](../Tests/Owner.lean#L71) proves this result with the intervening computation left arbitrary, including the exact position of its events. The intermediate time analysis uses 12 operations in its fixed-record accounting for the same overhead.

## Returning to the batch and the total bound

[`Engine.bounds`](../GMP/Near/Engine/Supply.lean#L266) provides both services. [`Horizon.Plan.responds`](../GMP/Horizon/Setup.lean#L177) applies [`Vista.Tariff.probe`](../GMP/Near/Vista/Probe.lean#L226) for the chosen orientation. [`Engine.Frame.hot_update`](../GMP/Near/Engine/Answer.lean#L125) preserves an installed service through deletion and color changes, and [`Epoch.Link.probe`](../GMP/Rotate/Registry.lean#L61) connects the result to the outer search. A query is charged once for its numerical encoding, including the possible third point, before visiting the lists.

The factor [`Engine.multiplier`](../GMP/Near/Engine/Charge.lean#L66) is one in the packed branch and a fixed power of $h=1+\lceil\log_2 w\rceil+\lceil\log_2 B\rceil$ in the other branch. [`Sunset.dates`](../GMP/Sunset/Invoice.lean#L56) charges both initializations and up to $b+1$ refreshes, including a possible final state with no success. [`NearCost.daily_bound`](../GMP/NearCost/Balance.lean#L38) handles the other work at these dates. In the near range $\ell\le\sqrt n$ and $b\le n^{1/1000}$, so even $\ell B^{140}$ has exponent at most $0.64$ up to a constant. This leaves room for the fixed logarithmic powers in Q1′. The estimate in [`Sunset.invoice`](../GMP/Sunset/Invoice.lean#L225) includes the individual and aggregate operations of the same batch.

Finally [`Time.Trace.sum_near`](../GMP/Time/Near.lean#L117) sums the contribution over bands $j=\lfloor\log_4 b\rfloor$. Where the ordinary branch is used, failure of the packed test gives $h=O(1+j)$. The geometric decay of the number of batches absorbs every fixed power of this factor. The near range therefore contributes $O(m\sqrt n\log(2n))$ without a residual iterated logarithm.
