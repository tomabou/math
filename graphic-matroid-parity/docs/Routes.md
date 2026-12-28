# One witness for each contact

The proof in [Section 13](Search.md#old-terminals) uses reachability and the fact that paths between old terminals cannot change. This supplement proves a stronger statement about the **two arrays accumulated over a sequence of registrations**. It also explains a boundary case. When a source causes a split, a new left outlet can serve that source immediately.

The statements and proofs are in `Tests/`. They quantify over arbitrary legal histories. They are checked by `bash replay.sh` and add no hypotheses to the solver.

## What can be recovered from the records?

Fix a valid [station](../GMP/Time/Search/CityVisit.lean#L49). A [legal history](../Tests/CityHistory.lean#L32) registers legal terminals on consecutive ticks starting at one and never reuses a terminal pin. A pin includes its side as well as its identifier. Write $X$ for the array of tickets for the small graphs and $Y$ for the array of directed arc records. Given only these arrays and the names of a source and a sink, there are two ways to witness a contact.

* Give a list of intermediate pins of a directed walk, stored in reverse order. Every required arc must be present in $Y$. There is no restriction on which walk to try.
* Give a site and a history row. Two tickets in this row of $X$ must bear the specified terminal names, and their stored samples must pass [the local edge test](../GMP/Time/Search/MiniIncidence.lean#L22). The inherited bits are part of that test.

The [witness predicate](../Tests/CityRecords.lean#L33) counts a walk by its list of vertices and a small graph by its address. A copy of the same record occupies another position in the array but supplies no new witness. A contact is defined separately, by [the geometric test](../GMP/Time/Search/CityVisit.lean#L128).

[`Sequence.measured`](../Tests/CityProof.lean#L71) proves that a contact has exactly one witness and that a noncontact has none. For $t$ registrations, if $D$ is the sum of the costs of startup and the $t$ calls, the same theorem gives

$$
D+|X|+|Y| \le \mathrm{startFee}+t\,\mathrm{price}.
$$

The two coefficients are [the startup allowance](../GMP/Time/Search/CityReady.lean#L459) and [the registration allowance](../GMP/Time/Search/CityReady.lean#L130). Both depend on the station parameters. This estimate uses the fixed-record convention. [The equality with the calls](../Tests/CityProof.lean#L35) identifies the output arrays and $D$ with a fold over the actual procedures. Each call to `City.arrive` starts with two empty arrays, exactly as in [the search driver](../GMP/Time/Search/CofferPush.lean#L31). [The fold](../Tests/CityProof.lean#L29) concatenates the returned records for purposes of observation. [The upload theorem](../Tests/CityUpload.lean#L18) verifies that `Coffer.push` passes each batch directly to the calendar and that the ordinary insertion guarantee and the uniqueness property hold together. It charges the two calls and twelve further operations. The solver need not retain cumulative logs or enumerate walks.

The [additional ticket estimate](../Tests/CityDual.lean#L37) bounds $|X|$ by $4\cdot 700000\,t$ times the station's step parameter after summation. The credit used in this argument is [determined by the actual directory](../Tests/CityDual.lean#L25).

## The split that admits a source

The source enters the current leaf at tick $c$. If the terminal's marks cause a split, the preparatory split and the registration have the same tick. For a newly created leaf $j$ that contains the point, the new arcs to a sink carry the source exactly when all of the following hold.

1. The parent was holding the sink.
2. The child no longer holds it.
3. The mask test accepts.
4. The child was born at or before $c$.

[The fourth condition](../Tests/WireBirth.lean#L45) is non-strict. With the other tests satisfied, [the first possible tick](../Tests/WireBirth.lean#L61) is the birth of $j$ itself. A strictly older source cannot pass this test. This also explains the asymmetry between a new left selection for an inherited sink and a direct right inlet for an inherited source.

## Why the location is unique

For a fixed source, follow a walk backwards. At a left port only the child on the point's branch can have carried the signal. At a gate the incoming type and signature are determined. At a chain union of length one at most one side child contains the source point. At a longer chain union the two halves have [disjoint supports](../Tests/WireStep.lean#L24) because membership in the middle region distinguishes the halves. Thus the [live predecessor](../Tests/WireStep.lean#L82), if present, is unique.

A path can also begin at a direct inlet. It cannot begin and arrive from a predecessor at that same pin. At a left inlet any later child is too young, and at a right inlet the corresponding left port is too young. [The inlet proof](../Tests/WireSource.lean#L28) verifies this at birth and [preserves it](../Tests/WireSource.lean#L63) through further splits. Induction on [a reversed walk](../Tests/WireSource.lean#L96) now gives uniqueness up to any relay.

For a [newly registered sink](../Tests/FreshOutlet.lean#L103), the first unmarked region on the source branch, if one exists, determines its parent. This parent occurs in exactly one reported zone. Marked singletons are separate. After a [later split](../Tests/WireSink.lean#L68), a reachable old outlet implies that the parent was already clear, while a reachable new outlet requires that the parent held the sink. The alternatives are disjoint. Together these facts give [at most one directed path at one site](../Tests/WireRoutes.lean#L28).

If instead the contact belongs to a small graph, only the leaf containing the point at the later registration can take the edge. Its row survives in the archive. Both endpoints in a later row would be inherited and would fail the edge test. [The disjointness proof](../Tests/UniqueRows.lean#L46) keeps the archived row separate from every directed route. The strengthened certificate is preserved by [posting](../Tests/UniquePost.lean#L77), [all preparations for one registration](../Tests/ExclusiveRun.lean#L54), and [the whole itinerary](../Tests/ExclusiveCity.lean#L111).

A terminal can occur at several sites. An intermediate pin on a walk is a relay with a unique site, so [the whole walk stays there](../Tests/CityPaths.lean#L88). The [first-coordinate rule](../GMP/Time/Search/CityVisit.lean#L143) gives one responsible site. This proves [the global alternative](../Tests/CityAlternative.lean#L72). The [ticket calculation](../Tests/CityRecords.lean#L58) and the [equivalence for both arrays](../Tests/CityRecords.lean#L78) turn the alternative into a statement about the records actually written.

## Stability under an arbitrary extension

Both output arrays for a prefix of a legal sequence are [prefixes of the final arrays](../Tests/CityPrefix.lean#L44). Every earlier witness persists. The geometric contact is independent of registration order, so if an old pair now has a witness, it already had one. Uniqueness identifies the two. Hence [the same list of pins or the same site and row](../Tests/CityPrefix.lean#L73) works throughout the rest of the history. The separate [old-vertex argument](../Tests/OldRoutes.lean#L73) also covers relay endpoints and does not require uniqueness at birth.
