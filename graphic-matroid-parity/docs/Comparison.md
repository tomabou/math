# How to find a qualifying row

Sections 11 and 12 of the paper give three implementations of a comparison with a changing set of rows. The same question occurs at many levels of a batch. A current column is given, sometimes a sum of two columns. Find one eligible row on which the entry is nonzero, or certify there is none. A specified color may have to be excluded. Both orientations occur. The procedure may return whichever correct witness its deterministic data structure encounters first.

The [structural guide](Structure.md) explains when a comparison makes progress. A nonzero row can lead to an actual pivot or trigger a check at a lower level. A failed check can cause a removal or a color merge. Here the issue is how to find the row without reading a large rectangle. All names in this guide are relative to `GMP`, `GMP.Panels.FrozenChart` or `GMP.Queries`.

## Corrections over an interval

Take states $s\le t$, numbered by the successes already committed. In one rectangle let $P,Q$ be the intervening pivot rows and columns. For a query column $x$ the correction at row $y$ is

$$
R^{(s)}[y,Q]\,R^{(s)}[P,Q]^{-1}R^{(s)}[P,x].
$$

The factor following the initial row vector is independent of $y$. Even if this factor contains entries inside a common shell, the only entries needing a step-function description in $y$ are those in the first factor. The algorithm never forms the inverse displayed here to support this query. It uses the identity to prove which rows must have equal contributions.

The proof follows the actual pivot sequence. [`Bag.Drift.retained`](../GMP/Correction/Drift.lean#L82) and [`Bag.Drift.advance`](../GMP/Correction/Drift.lean#L89) track how the old contribution changes after a commitment. [`Itinerary.Travels.whole`](../GMP/Correction/History.lean#L77) composes the changes. Delete all rows invalidated by a pivot before installing its thresholds. Each new pivot column at the reference state is a sum of step functions of individual row coordinates on the surviving rows. Between successive thresholds on an axis, that axis contributes the same value. A tuple of interval names specifies one endpoint of a graph edge. Use the remaining coordinates for the other endpoint, and keep a side bit with each name. Two identical tuples on different sides need not contribute the same bit.

For a fixed query write $r_e$ for the current value and $g_e$ for the reference value of row $e$. The calculation gives endpoint potentials $a$ with

$$
r_e=g_e+a(u_e)+a(v_e)\qquad\text{in }\mathbb F_2.
$$

[`Anchor.Model.signature`](../GMP/Queries/Anchor/Signature.lean#L51) and [`Anchor.Model.potential`](../GMP/Queries/Anchor/Potential.lean#L28) formalize the passage from threshold comparisons to potentials. The latter depend on the query. They are witnesses in the proof, outside the input and the mutable tables.

## Why test closed walks?

On a closed walk each potential occurs an even number of times. Thus the sum of the $g_e$ equals that of the $r_e$, counting repeated occurrences. An odd walk gives a real witness after testing its rows individually. If all the walk sums vanish, a small collection of marked occurrences remains to be tested.

For radix $F$ and $N$ names, choose $d$ with $F^d\ge N$. Start with one edge per walk. At stage $j$ both endpoints of a walk agree in their first $j$ digits. Group walks by start and by the next digit of their end. Mark the occurrences of the first walk of each group. For consecutive walks in a group, reverse the first and concatenate the second. The resulting endpoints agree in one more digit. After $d$ stages the walks close.

If the next-stage bits are zero, consecutive walks of the old group have equal bits. If its marked occurrences also have bit zero, every walk of this group has bit zero. Induction backwards reaches the original edges. [`Digit.Dynamic.Shape.query`](../GMP/Queries/Digit/Guarantee.lean#L92) proves this implication. The mark bound is $NF(2^d-1)$ including multiplicities. In a circular list an edit changes at most one first walk and three joins. [`Digit.Dynamic.Own.step`](../GMP/Queries/Digit/Simulation.lean#L86) handles those updates.

The actual searchable structure and the simpler materialized version share this argument. Their costs are distinguished as follows.

| Structure | Where to look |
| --- | --- |
| Materialized lists with no search index | [`Dynamic.changed`](../GMP/Queries/Digit/System.lean#L73) and [`Dynamic.answer`](../GMP/Queries/Digit/System.lean#L79) expose the separate reduction. The [edit recurrence](../GMP/Queries/Digit/Build.lean#L54) has $C_0=1$, $C_{j+1}=54+3C_j$. |
| Searchable lists with notifications | [`Net.move_spec`](../GMP/Queries/Net/Search.lean#L89) uses $D_0=r+2$, $D_{j+1}=69+3D_j$, where $r$ is the cost allowance of the terminal index. [`Net.rateMove_poly`](../GMP/Queries/Net/Search.lean#L70) keeps the dependence on key width polynomial at fixed depth. |
| Reporting an original row | [`Net.Valid.answer`](../GMP/Queries/Net/Answer.lean#L34) relates a query to the active rows and marks. [`Net.Valid.locate`](../GMP/Queries/Net/Locate.lean#L93) and [`Net.pick_checked`](../GMP/Queries/Net/Pick.lean#L51) include the individual tests on the chosen walk. [`Marks.drain_spec`](../GMP/Queries/Marks/Drain.lean#L72) transfers occurrences of representatives. |

All the walks are bounded in length by $2^d$. This constant can be very large. [`Levels.static_depth`](../GMP/Queries/Levels/Bits.lean#L33) justifies using $d=256\cdot32\cdot22$ in the common bounds. Each occurrence is stored separately. The fixed depth is based on vertex names, independent of the much larger range of occurrence positions. [`Bounds.Input.fits`](../GMP/Queries/Bounds/Fit.lean#L47) and [`Levels.Major.occupied`](../GMP/Queries/Levels/Magnitude.lean#L54) bound the actual names. The [calendar audit](../GMP/Audit/Calendar.lean) gives explicit polynomial estimates.

## A comparison is itself a program

To check $a<b$ for two $u$-bit indices, try each possible highest differing digit. At that digit require a zero on the first side, a one on the second, and equal quotients above the digit. [`Keys.hit_less`](../GMP/Queries/Keys/Less.lean#L101) proves this test. Conjunction uses a product of tag ranges and disjunction a disjoint union. The [fixed Boolean expression](../GMP/Queries/Keys/Parity.lean) for the walk parity only needs a polynomial number of tags in $u+1$, with the degree fixed before the input. Each enabled tag has a key. [`Keys.Format.find_spec`](../GMP/Queries/Keys/Trie.lean#L81) checks a binary trie search on those keys one digit at a time.

Copy a row to the channel for its value at each color bit. Against a forbidden color, use the opposite bit at each position. Every allowed row occurs at least once. When no color is forbidden, use both choices. A color merge moves the smaller class, charging a row only logarithmically often. Private links between steps have their own channels. An already used predecessor can have a nonzero correction even if the original part of its column vanishes. See [`Tracks.eligible`](../GMP/Queries/Tracks/Registered.lean#L46), [`Tracks.issued`](../GMP/Queries/Tracks/Issued.lean#L47) and [`Tracks.query`](../GMP/Queries/Tracks/Query.lean#L62) for the short case.

## Opening, changing and closing intervals

Let $w=\lceil\log_2(2n)\rceil$, $a=2^{\lceil w/4096\rceil}$ and $F=a^{16}$. In one hierarchy the time widths descend by factors at most $a$ over 4,096 levels, down to a final table of individual rows. The largest width covers the rounded time horizon. A child contains marked occurrences of its parent and rows passed directly to it. New rows during an interval and rows encountered in a split of a coordinate block can take this direct route. [`Ordered.scan_bound`](../GMP/Queries/Ordered/Window.lean#L24) controls a threshold scan, and [`Anchor.Listed.charge`](../GMP/Queries/Anchor/Charges.lean#L44) bounds the cost reserved for visits.

At a depth $j$ let $I_j$ count the input records at openings and $D_j$ the later changes. Write $K_j$ for the sum of the mark bounds at those openings. The opening rule can pass a marked occurrence to at most $a$ children. The subsequent changes to the child inputs total $O(D_j+I_j/a)$. Thus $Y_j=I_j+aD_j$ satisfies

$$
Y_{j+1}\le C(Y_j+aK_j).
$$

The factor $F$ from the number of digit groups occurs in $K_j$. Multiplying each earlier edit by that factor at every depth would give a much weaker estimate. The Lean proof reserves the work of a later child opening or closing at the time a row starts to bypass a graph. [`Schedule.build_one`](../GMP/Queries/Schedule/Result.lean#L48) assembles the routines for H1 and J2. [`Schedule.build_two`](../GMP/Queries/Schedule/Result.lean#L63) uses two consecutive hierarchies for J3. The schedules allocate space once per depth and work for processes that stop early.

## J2 and J3

In **J2**, rule S closes a shell when first used. A remaining row and a pivot column therefore belong to different blocks after the deletions. Use the tree of the interval start and four scalar coordinates. The two vertex names then contain two coordinates each. The rounded horizon is $O(b)$, with $b$ the batch cap. [`Bounds.volume_pair`](../GMP/Queries/Bounds/Volume.lean#L34) accounts for a factor $b^2$.

In **J3**, rule T can change labels of a previously selected prefix. The upper hierarchy keeps the original tour and includes all old thresholds. It divides the $O(b)$ states into $O(\sqrt b)$ periods of $O(\sqrt b)$ states. The lower hierarchy changes to the tour of its own reference state, including the corrected coordinates, now with four axes per endpoint. The mark bounds scale as $b^2$ in the first hierarchy and $(\sqrt b)^4$ in the second. They add before multiplying by the number of periods. [`Bounds.volume_upper`](../GMP/Queries/Bounds/Volume.lean#L43) gives the resulting $O(b^{5/2})$ factor.

When the selected prefix changes, the new path can differ on every label. [`Panels.FrozenChart.word_query`](../GMP/Panels/Word/Service.lean#L334) gives indexed access to the relevant path. [`Panels.Thick.Census.Printed.length`](../GMP/Panels/Thick/Census.lean#L617) counts the labels of the current exchange. [`Panels.Thick.device`](../GMP/Panels/Thick/Device.lean#L335) combines the corrected coordinates and the exact mixed entries, including both orientations. The costs for the selected labels over all states are covered by $\widetilde O(m+\ell b^2)$, with the additional preparation $O(b\ell^2 w)$ charged by the [cap constraint](../GMP/Capped/Policy.lean#L80).

The resulting procedures are [`Press.two_name_program`](../GMP/Mid/Finish.lean#L55) and [`Third.program`](../GMP/Third/Finish.lean#L62), the latter applied at [`Third.three_name_program`](../GMP.lean#L55). Their per-batch bounds use $Fa^5=O(n^{1/64})$. The [timing guide](Timing.md) explains why both fit the uniform total.

## H1 and the four-endpoint repair

Short lengths have no effective cap. A nontree row can be represented by four endpoint occurrences grouped into two pairs. Crossing either auxiliary path can return a candidate. If the true bit is zero, both paths may cross. Repeating the same geometric test without changing anything would not terminate.

1. Prove the color hypotheses before changing the pairing. The known colors held by the procedure can differ even when the true colors agree. [`Panels.Direction.possible_iff`](../GMP/Panels/Direction/Palette.lean#L247) describes the lower-level comparison. [`Bag.tracks`](../GMP/Panels/Direction/Origins.lean#L68) and [`Bag.agree`](../GMP/Panels/Direction/Agreement.lean#L392) relate the two heads and the recorded anchor. [`Records.directions`](../GMP/Panels/Direction/Geometry.lean#L12) supplies the hypotheses along the actual evolution.
2. [`Four.Scene.Sound.resolve`](../GMP/Four/Resolved.lean#L73) proves the three assertions of the four-endpoint lemma. They restrict how free edges can lie on two paths, how a zero contact of another color can split them, and which color can first distinguish two free edges.
3. [`Four.Scene.repair`](../GMP/Four/Seal.lean#L69) identifies the unique split at the first distinguishing level. [`Four.Scene.pick_split`](../GMP/Four/Once.lean#L25) selects the new pairing from two bits. [`Four.Scene.Sound.correct`](../GMP/Four/Once.lean#L37) supplies its invariant. [`Four.Scene.Seal.move`](../GMP/Four/Motion.lean#L79) carries the invariant to a later state, using the change of coordinates proved in [`Bag.move_cut`](../GMP/Panels/Direction/Motion.lean#L183). [`Bag.Evidence.review`](../GMP/Panels/Direction/Inheritance.lean#L291) applies the persistence proof when processing a row. The separate [`Four.Scene.once`](../GMP/Four/Once.lean#L42) states the no-second-repair consequence directly.
4. [`Posts.Holds.replace`](../GMP/Queries/Posts/Repair.lean#L25) handles the change to the registered occurrences. A deletion, color merge or repair can restart a descent, but each interruption consumes one of the bounded changes. Between interruptions a descent passes down $O(\ell)$ levels. A total of $O(m\ell)$ searches suffices.

[`Bounds.volume_short`](../GMP/Queries/Bounds/Volume.lean#L20) and [`Bounds.short_cost`](../GMP/Queries/Bounds/Regimes.lean#L12) supply the cost estimates. [`Records.short_program`](../GMP/Panels/Direction/Geometry.lean#L16) is the complete procedure for this range. Its $\widetilde O(n^{1/64}m\ell)$ charge per batch is summed with the rule-S restart count in Section 15.
