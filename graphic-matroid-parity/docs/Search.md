# Reading the proof of the ordered search bound

Algorithm 2 defines the order of a round. The section “Synchronized search in a graphic representation” proves the bound (U1). The algorithm finds the first contact required by an ordered scan, or records the state at the end of a prescribed prefix. This order matters because an insertion can change the active blocks and add new positions during the scan. The frozen state also supplies the batch algorithms with their coordinates and paths.

Begin at [`GMP.Search.U1.correct`](../GMP/Time/Search.lean#L29). Its proof fits on one line because it instantiates two large arguments. [`Forge.correct`](../GMP/Time/Search/ForgeWorks.lean#L217) turns a priced search implementation into four verified methods. [`Amort.priced`](../GMP/Time/Search/AmortTotal.lean#L205) proves the required price for the concrete program. Names in this guide are relative to `GMP.Search` unless fully qualified.

## What the solver uses

The [reduced instance conditions](../GMP/Time/Search/Compact.lean#L17) are $n,m>0$, $n\le 4m$ and $m\le n^4$. These bounds allow setup proportional to $n$ and make $\log(2m)=O(\log(2n))$. They apply inside the algorithm. The [main theorem](../GMP.lean#L70) accepts the original dimensions. [`GMP.combine`](../GMP/Solver/Combine.lean#L19) passes the same four methods to the solver before the input graph is known.

Read the four fields of [`Schedule.Correct`](../GMP/Time/Search/Methods.lean#L21) alongside the paper. Write $\ell=2k+1$ and let $J$ be the current selection on the board.

| Method | Input beyond the board | Guarantee |
| --- | --- | --- |
| `probe` | The odd length $\ell$ | Given the short-length range and a lower bound $\ell$, return the board and a Boolean equivalent to a hit at that length. |
| `next` | None | Given independence, return a shortest improvement or certify optimality. |
| `freeze` | The number $k$ of completed rounds | Given the lower bound, return an archive for the completed prefix, including the origin of the recorded units and paths. |
| `both` | The same $k$ | Given a hit at $\ell$, return the two adjacent states and the exact day and endpoints of the hit. |

[`Schedule.PairOf`](../GMP/Time/Search/Snapshots.lean#L56) specifies what the two archives share. It includes agreement of the underlying tree rows and stability through the last partial round. The proof of `Agenda.Funded.both` charges recording both states. A subsequent implementation can therefore compare them without reconstructing either for free.

The common [search allowance](../GMP/Time/Units.lean#L17) at parameter $r$ is

$$
m w + (1+r)n^{1/4},\qquad w=\lceil\log_2(2n)\rceil .
$$

The methods use the relevant parameter for each call. For example `probe` uses the odd length and `freeze` uses the completed round count. The bound for `next` uses the [span of the actual response](../GMP/Outer/Laws.lean#L27), namely the distance of the returned gain from $J$ or $n$ on a miss. Its Boolean tag is true on a miss.

## From the reference order to the measured run

[`GMP.Search.runUntil`](../GMP/Search.lean#L26) gives the semantic starting point. A successful reference execution returns a state and two endpoints. Projecting their paths gives the new selection. The proof of `prefix_spec` uses the certified ordered search over a pair matrix to show what a hit or a miss implies.

The central comparison is [`Ordered.Input.measured`](../GMP/Time/Search/HI.lean#L72). After decoding, the state and tag from the numerical run agree with `UMP.HI.Reverse.execute`. On the very same result the charge for $k$ rounds is at most the initial credit plus $1+k(4A+27)$, where $A$ is the allowance per phase transition. [`Schedule.Agenda.Funded.observed`](../GMP/Time/Search/Observed.lean#L28) applies this comparison to a checkpoint, including initialization, release and the cost reserved for reading its state.

To follow the equality in `measured`, start with [`Ordered.Rounds.Realization.round_spec`](../GMP/Time/Search/Refinement.lean#L121). One round consists of Grow and Join. The [two scan laws](../GMP/Time/Search/Grids.lean#L72) express what each scan must do at its first admissible position. This formulation allows the implementation to skip many pairs. The requirement is that the next admissible action is present, carries the correct priority and induces the specified update. [`Ordered.Device.Storage.refines`](../GMP/Time/Search/Drive.lean#L115) verifies the dispatch loop. [`Ordered.Rounds.Prices.run_bound`](../GMP/Time/Search/Budget.lean#L94) supplies the charge.

## Which contacts need to be seen

On round $i$, Grow visits scan positions of level $i$ and takes previously undiscovered input pairs in the order of their first touched endpoint. Join works on day $D=2i+1$. It looks for contacts with $f_x+f_y=D$ and $f_x>f_y$, ordered first by the key of $x$ and then by the key of $y$. The key consists of the level and the insertion slot. The two endpoints must be in different current blocks. An edge between trees returns an augmentation. A contact within a tree can create more work on the same day.

Two facts explain how the implementation can respect this rule.

* [`Climb.Visible.history`](../GMP/Time/Search/Parents.lean#L111) locates every pending predecessor on an actual scan list. [`Climb.actual_batch`](../GMP/Time/Search/Actual.lean#L102) establishes the order of the incoming labels, including a pivot that inserts a tip in the conceptual order. [`Motions.Move.slots` and `fixed`](../GMP/Time/Search/MotionActive.lean#L172) show that an old slot and its physical representation persist.
* [`Motions.safe`](../GMP/Time/Search/MotionActive.lean#L85) handles both discoveries and contractions. The delicate contraction case is [`Physical.merge_safe`](../GMP/Time/Search/Past.lean#L120). A newly listed position cannot touch an old position at a date already past. This includes physical contacts that are now internal. The stronger conclusion allows the machinery for generating candidates to ignore current block membership until screening.

A low or high turn may generate duplicates. [`Screen.run_spec`](../GMP/Time/Search/ScreenResults.lean#L438) gives the result and charge for a filter with a temporary directory. At a high turn one retains the earliest candidate per eligible block. Later contacts into a block already joined to the current one cannot become external again. The candidates that survive sorting still undergo the actual block test before the action.

## From a forest to two contact mechanisms

[`Intervals.fundamental_eq`](../GMP/Time/Search/Intervals.lean#L104) connects the matrix representation with a preorder test. A tree edge occurs on the path between two endpoints exactly when its subtree contains one endpoint. A scan position can involve two units after an insertion. Over the binary field, the operation on such a representation is addition modulo two. [`Geometry.exact_contact`](../GMP/Time/Search/Coords.lean#L48) reduces a nonzero contact to one of two directed tests. With tree-side units $e,f$ and symmetric difference $W$ of the other side's paths, the required bit is $[e\in W]+[f\in W]$.

To determine the contribution of $e$, group levels of the binary cluster decomposition. Mark the incoming edges at the path endpoints. Outside marked children, the boundary determines the part of $W$ in a child. [`Geometry.place`](../GMP/Time/Search/MarkSlots.lean#L15) uses zero for a mark outside the node and one plus the binary route inside it. A child reached early at a leaf takes only zero padding. This keeps distinct nonempty children separate. Once the contribution of $e$ is fixed the question about $f$ is a prescribed membership bit.

The second coordinate uses a changing partition. A region can be a cluster with a descendant cluster removed. [`Parcel.divide_spec`](../GMP/Time/Search/WeightedSplit.lean#L87) sorts a multiset of marks, uses the two third-quantiles, and bounds the entire division cost by $129+t(74+40w_t)$ for $t$ marks and $w_t=\lceil\log_2(2t)\rceil$. [`Depot.check`](../GMP/Time/Search/DepotPrecheck.lean#L26) tests the load before adding an occurrence. Repeated marks count separately. The [four marks of a tree-side occurrence](../GMP/Time/Search/PieceBase.lean#L36) all have rank $f$. A nonsingleton receives at most four new marks at once. With threshold $T_0$, a nonsingleton child starts with at most $5T_0/6$ inherited marks by [`Depot.Cut.bound_child`](../GMP/Time/Search/DepotWeight.lean#L25). This slack pays for future splits. All the marks can coincide at a singleton. It [answers directly](../GMP/Time/Search/WireSelect.lean#L28) and [retains no list for splitting](../GMP/Time/Search/PieceTokens.lean#L53).

The history of these splits supports two kinds of reports.

1. **Directed routes.** A region with no relevant mark can use its boundary to route the contact through relays. [`Atlas.Segment.border`](../GMP/Time/Search/AtlasReach.lean#L33) identifies the children off a marked path as unmarked branches with an active parent. [`Wire.Site.Delivery.complete`](../GMP/Time/Search/WireComplete.lean#L59) is a useful point to inspect the delivery argument. Grow propagates minimum active sink marks backwards. Join propagates source marks forwards and reserves the event when the two marks meet across an arc. In [`Network.High.first`](../GMP/Time/Search/High.lean#L138), suppose there are both an earlier reaching source and an earlier reachable sink at the same relay on a first required path. Their three earlier contacts connect the two endpoints, contradicting the block test. Thus the path has a transition from a minimum source to a minimum sink, yielding the required event. The argument uses [`Network.Low.for_turn`](../GMP/Time/Search/Low.lean#L71) to ensure the relevant low mark has arrived in time.
2. **Small graphs.** An occurrence sharing a nonsingleton region with a relevant mark uses a stable slot. [`Mini.edge`](../GMP/Time/Search/MiniIncidence.lean#L22) tests the prescribed membership bit and excludes jointly inherited occurrences. This preserves earlier assignments when a split creates copies. The six ordered endpoint lists are implemented by scalar rank searches. [`Mini.feed_spec`](../GMP/Time/Search/MiniMeter.lean#L49) describes the comparisons against the old slots produced by an update.

To see these arguments meet, open [`Phase.contact`](../GMP/Time/Search/CartSelect.lean#L109). It uses [`Quire.Archive.coverage`](../GMP/Time/Search/QuireReserve.lean#L122) for the physical incidence relation and [`Windows.join_window`](../GMP/Time/Search/WindowHigh.lean#L377) for the first live ordered candidate.

## Old terminals

Section 13.5 needs stability through a split. Let $i$ and $k$ be old vertices and consider a path in the larger graph beginning with $i\to j$ and ending at $k$. If $j$ is on the left, its birth time is at most that of $i$. On the right all subsequent vertices are on the right and birth times are nondecreasing. Thus in both cases

$$
\operatorname{birth}(j)\le\max\{\operatorname{birth}(i),\operatorname{birth}(k)\}.
$$

The [age inequality](../GMP/Time/Search/StreetPole.lean#L147) and the [growth conditions](../GMP/Time/Search/StreetPole.lean#L116) imply that $j$ was already present. Every new arc has at least one new endpoint. Hence $i\to j$ is old. Applying this argument to the suffix shows that the whole path is old. Conversely all old arcs persist.

The search uses [this step](../GMP/Time/Search/HubSort.lean#L23) when propagating low marks. The [registration proof](../GMP/Time/Search/TransitLaunch.lean#L370) obtains the conditions from [the actual insertion](../GMP/Time/Search/StreetPole.lean#L287) for either orientation. The supplement [`old_terminals`](../Tests/OldRoutes.lean#L105) applies the same conditions to an arbitrary ordered list of arcs. For each pair of old terminals, exactly the same lists are possible before and after registration. The [iterated version](../Tests/OldRoutes.lean#L73) applies to every finite sequence of such changes. In particular [a route that is unique stays unique](../Tests/OldRoutes.lean#L87).

The [registration number of a source](../GMP/Time/Search/WireSources.lean#L24) can equal the birth number of the new region. A left selection accepts this source even when its registration triggers the split. [The exclusion](../GMP/Time/Search/WireAges.lean#L30) applies only to strictly older sources. [One witness for each contact](Routes.md) proves existence, uniqueness and stability for the actual output arrays of arbitrary legal registration histories.

This stability does not make every report unique. Coincident marks can produce repeated records. The implementation charges each record and [filters the reports](../GMP/Time/Search/ScreenResults.lean#L438) before the next action.

## Why the reservation bound suffices

In a small graph an eligible vertex points to the first neighbor outside its component. Reserve a pair when its ends point to one another. A change of pointer preserves the reservation. A union connecting the ends makes the scheduled event harmless. [`Mini.Local.Phase.Timely.first`](../GMP/Time/Search/MiniPending.lean#L56) proves that the first due pair selected after issuing the outstanding mutual reservations is minimal among the eligible pairs for that day.

There is a subtle order issue when Join creates a high position. The first pass for the old high positions may already have run to the end of the day. Its component partition $E$ can therefore depend on outputs whose turns have yet to occur. The second partition $C$ records only the outputs at turns of newly created high positions. A fresh turn uses $C$ to skip a contact only when earlier such outputs already justify the skip. It also joins the emitted ends in $E$. The two partitions persist. See [the prefix coverage predicate](../GMP/Time/Search/MiniCovered.lean#L23) and [`Mini.Local.Phase.History.output`](../GMP/Time/Search/MiniPrepass.lean#L18) for the first pass. For the fresh turn [`Mini.Local.Turn.run_spec`](../GMP/Time/Search/MiniFresh.lean#L27) gives both the history and a charge linear in one plus the number of emitted signals.

Bounding the number of successful unions alone would leave pending reservations uncharged. [`LocalGraph.Ledger.reservation_bound`](../GMP/Time/Search/Reservations.lean#L77) injects every distinct reservation into one of three copies of a vertex and a binary rank. The proof completes the union forest conceptually, ordering the larger child first. Assign a reservation to the first union connecting its ends. Charge the high vertex for its first assignment or when the component size at least doubles from its preceding assignment. Otherwise charge that vertex under a second tag if its distance from the exclusive right boundary in leaf order at least doubles. The remaining tickets charge the low vertex using that second rank. [`LocalGraph.Ledger.low_unique`](../GMP/Time/Search/Suffix.lean#L131) proves that two of these tickets cannot coincide. A graph with $q\ge 1$ arrivals therefore creates at most $3q(1+\lfloor\log_2 q\rfloor)$ reservations including pending ones. With no arrivals the count is zero. This argument allows arbitrary high arrivals and depends on the increasing order of low arrivals.

The cost proof applies this counting lemma to the actual issue history. The chain runs through [`LocalGraph.log_bound`](../GMP/Time/Search/Ledger.lean#L82), [`Orbit.Table.bound`](../GMP/Time/Search/OrbitTally.lean#L44) and [`Cert.issued_bound`](../GMP/Time/Search/CertFresh.lean#L302). At the last step one can use the larger rank limit from the slot capacity while retaining the actual arrival count as the linear factor. This distinction is important when many graphs contain only a few vertices.

### Why a fresh turn checks its own partition

The following local schedule illustrates the need for two partitions. It uses only the rules for a small bipartite graph. Take the high keys $h,g,x,b$ in this order with levels $5,5,5,7$, and the low keys $a,c,u,v$ with levels $2,2,4,4$. Give the graph the eight edges

$$
ha,\ gc,\ hu,\ gv,\ xu,\ xv,\ ba,\ bc .
$$

An edge is due on the sum of its two levels. Activate $a,c$ on day 5 and $u,v$ on day 9. The high positions $h,g,b$ are fresh on day 7 and $x$ is fresh on day 9.

| Stage | Outputs | What the outputs certify |
| --- | --- | --- |
| Day 7 | $ha,gc$ | Two nontrivial components in both partitions. |
| Day 9, advance processing of old highs | $hu,gv,ba,bc$ | In $E$ the path from $u$ to $v$ already goes through $b$. |
| Day 9, fresh turn of $x$ | $xu,xv$ | In the actual high order only $hu,gv$ have preceded $x$ today. |

After $xu$, testing $E$ alone would suppress $xv$. No path then certifies this omission in the prefix ending at $x$, since both edges at $b$ come later. In $C$, the vertex $v$ still lies outside the class of $x$, so the fresh turn outputs $xv$. This is the prefix condition used when a search ends partway through the day.

## Why skipping turns and stopping early are sound

[`Windows.feed`](../GMP/Time/Search/WindowHigh.lean#L129) quantifies over a product of all positions in range. This construction supplies a witness inside a proof. The list in the checked run comes from the [calendar](../GMP/Time/Search/CalendarInsert.lean#L58). Every deferred high activation has a key ahead of its cursor, including a high position with no copies yet. [`Mirror.OK.firstSent`](../GMP/Time/Search/MirrorFirst.lean#L392) covers either source of contacts. To force the first low neighbor in an opposite block, [`Day.responses`](../GMP/Time/Search/CycleUnit.lean#L223) applies the argument with just two colors, membership in that block and its complement. An earlier contact crossing this cut would contradict the low minimum or the processing of previous turns. [`Day.done`](../GMP/Time/Search/CycleUnit.lean#L119) excludes a remaining active contact when both the list and schedule are exhausted.

The [credit for an unprocessed suffix](../GMP/Time/Search/TollsTrim.lean#L72) with $l$ items and $a$ distinct live groups is $(N-a)r+300l$, where $N$ is the slot bound and [$r\le654w$](../GMP/Time/Search/AmortTotal.lean#L98). Loading $a$ representatives into an empty list [releases the sorting charge](../GMP/Time/Search/TollsTrim.lean#L94). Each skipped item frees another 300 units. A move can lose at most [two classes per arriving label](../GMP/Time/Search/MotionActive.lean#L313), so [`Purse.upload`](../GMP/Time/Search/PurseFlow.lean#L167) replenishes the credit from the registration budget. There is no $Nr$ setup fee per turn. A partial final turn can leave its suffix intact. [`Prices.span`](../GMP/Time/Search/Stop.lean#L34) charges through round $j$ inclusive on a hit in round $j$, even with more fuel available.

## Checking the scalar indices and preprocessing

The constructor checks and the time bound are part of the main proof. The additional theorems in the audit files let a reader inspect individual address ranges and constants. [`GMP.Cost.Checked`](../GMP/Time/Checked.lean#L64) enforces the program constructors. [`GMP.Execution.checked_iff`](../GMP/Execution/Erase.lean#L102) expresses this condition by an equivalent syntax with primitive events. [`GMP.same_execution`](../GMP/Solver/Certificate.lean#L48) equates the numerical run with the output and primitive trace length on every input. The dimensions and address bounds below give additional, concrete information about the integers used in this search.

* **Parameters.** The [parameter definitions](../GMP/Time/Search/DialsAll.lean#L17) use $s=\lceil\log_2(2w)\rceil$, $\lambda=1+\lfloor s/10000\rfloor$ and $K=2^{5\lambda}$. The Lean names are `Dials.order`, `Dials.stride` and `Dials.slots`. This small $K$ is the slot limit of one graph. The large labels, levels and scalar keys live in separate arrays.
* **Relation tables.** There are $2^{K^2}$ possible relation numbers and one row for each ordered pair of numbers. [`Mini.record_spec`](../GMP/Time/Search/MiniRecord.lean#L17) describes the nine results, including the Boolean product. The program generates the entries by scalar tests. Each operation on a local relation reads a precomputed row with a fixed number of fields. These are ordinary scalar address calculations and record reads. [`Audit.relations`](../GMP/Audit/Search.lean#L94) verifies three copies with their generation cost and proves $2K^2\le w+2048$. The uniform additive constant covers the small values of $n$. [`Audit.inspect`](../GMP/Audit/Search.lean#L114) proves the address valid and checks the bounds on all 27 scalar fields in the fixed record. [`Audit.sublinear`](../GMP/Audit/Sublinear.lean#L73) proves that the total number of rows plus construction work is $o(n)$. This is an asymptotic bound with a very large threshold. [`Audit.masks`](../GMP/Audit/Search.lean#L164) handles the geometric selector tables separately.
* **Predecessors.** [`Audit.dictionary_size`](../GMP/Audit/Search.lean#L203) bounds the universe $U$ by $(4N)^4$ for $N=2n+1$. At height $j>0$ with radix $a=U_{j-1}$, computing the [child address](../GMP/Time/Search/VEBScalar.lean#L55) $p+2+a^2(i+1)$ costs two multiplications, three additions and four assignments. The sparse tree reserves $U^2+1$ indices and the payload store reserves $U$. [`VEB.put_spec` and `get_spec`](../GMP/Time/Search/VEBDictionary.lean#L27) bound insertion and lookup by $180+369h$ and $91+151h$, respectively, at height $h$. [`GMP.Cost.Sparse.probe_checked` and `setAt_checked`](../GMP/Time/Sparse.lean#L66) supply the separate proofs that the charged operations give the required values even on previously untouched cells.

* **Event calendar.** [`Relay.name`](../GMP/Time/Search/RelayOrigin.lean#L18) encodes a level $f$ and slot $j$ by $1+bf+j$ for $b=6m+3n+4$. Quotient and remainder recover them. [`Audit.layout`](../GMP/Audit/Search.lean#L290) bounds the tournament capacity by $47m$ and checks that the sparse key and date range $[0,b^2+1)$ fits the radix passes. [`Audit.daily`](../GMP/Audit/Search.lean#L217) gives $R^4\le 64n$ for the base $R$ used by [`Radix.sort_spec`](../GMP/Time/Search/RadixPrice.lean#L145). The 64 passes therefore cost linear work in the entries plus $O(n^{1/4})$ per day. [`Audit.relay`](../GMP/Audit/Search.lean#L258) separately proves injectivity on valid relay names and bounds their address space by $2(10000n^4)^{11}$.

Finally, [`Amort.visited`](../GMP/Time/Search/AmortCatalog.lean#L37) bounds the number of grouped levels times the stride by $21w$. Thus work proportional to $s$ per visit still fits a total proportional to $w$ per terminal. The charges for splitting, registration, wiring and setup are collected in [`AmortTotal.lean`](../GMP/Time/Search/AmortTotal.lean). The initial reserve and the daily term enter [`Service.funded`](../GMP/Time/Search/ServiceReady.lean#L217), closing the accounting used by `U1.correct`.

For a small executable check, [`Tests/U1.lean`](../Tests/U1.lean) exercises every ordered pair of relations on two slots, predecessor updates including a zero payload, and sorting with repeated keys. The two-slot example keeps exhaustive evaluation practical. The proof of (U1) uses the general parameter formulas above.
