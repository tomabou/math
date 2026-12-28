# From forest exchanges to single pivot entries

This guide follows §§2–10 of *A Deterministic Algorithm for Graphic Matroid Parity*. Read the proof from either end. [`GMP.main`](../GMP.lean#L70) uses [`uniform_solver`](../GMP.lean#L59) and [`GMP.combine`](../GMP/Solver/Combine.lean#L19). The latter supplies five batch implementations to [`Shelf.solver_of_clients`](../GMP/Panels/Schedule/Bridge.lean#L70). The same bridge attaches the ordered graph search to each implementation. At the opposite end, a single contact between two unused slots must agree with the Schur complement of every earlier pivot. Sections 9 and 10 explain how to check that agreement without forming the dense matrix.

Names below are relative to `GMP.Panels` and its `FrozenChart` namespace unless qualified. An argument $h$ of type [`GMP.Panels.FrozenChart`](../GMP/Panels/FrozenChart.lean#L22) certifies a particular frozen archive. A state $B$ of type [`h.Bag`](../GMP/Panels/Bag.lean#L34) describes successful extensions of that archive. Its `days` field counts successes, and `proposal` is the current set of changed input pairs. The distinction matters because a new terminal path can replace the entire earlier choice inside a shell.

## 2. The distance lower bound

[Distance.lean](../GMP/Distance.lean) defines `GMP.Lower` and `GMP.Tight`. A lower bound $\ell=2k+1$ at a feasible selection $J$ only excludes a *single* augmentation of shorter length. Why does this say anything about a much larger feasible selection $T$? The proof of [`Lower.comparison`](../GMP/Distance.lean#L40) invokes two results from the [pinned UMP dependency](../lakefile.toml). [`UMP.project_comparison`](https://github.com/tomabou/linear_matroid_parity_nr32/blob/e239aabf281d5200566e0c545d35a6824c868acb/UMP/Projection.lean#L74) preserves the independence needed to lift gains back through a projection. [`UMP.Augment.comparison_bound`](https://github.com/tomabou/linear_matroid_parity_nr32/blob/e239aabf281d5200566e0c545d35a6824c868acb/UMP/AugmentCompare.lean#L93) extracts the bound from disjoint gains. The result is

$$
  \ell (|T|-|J|) \le |J\triangle T|.
$$

`Lower.deficit` and `Lower.gap` give the numerical bounds used by the outer loop. An undone change costs two in the exact symmetric-difference identity. [`Tight.append`](../GMP/Distance.lean#L113) combines this identity with the distance lower bound to prove that consecutive tight updates at the same length compose and their supports are disjoint. [`Tight.support_subset`](../GMP/Distance.lean#L125) gives the inclusion needed for restarts. [`Tight.retain`](../GMP/Distance.lean#L147) explains why a completion with some source columns already removed can be reduced again. These facts apply to the endpoints of entire batches.

## 3. Freezing the search

Follow [`GMP.Search.U1.correct`](../GMP/Time/Search.lean#L29) into [`GMP.Search.Schedule.Plant.Working.correct`](../GMP/Time/Search/Interface.lean#L30) and [`FrozenChart.assemble`](../GMP/Panels/FrozenChart.lean#L39). The freeze call returns a snapshot of a specific search that completed $k$ rounds. The [`GMP.Search.Frozen.Archive`](../GMP/Time/Search/Freeze.lean#L18) stores names, search paths, scan order and cut data. The chart supplies the invariants linking them to the alternating table in UMP. In particular, the scan order used by realization comes from the actual search.

The prices of [FrozenPrices.lean](../GMP/Panels/FrozenPrices.lean) discard zero-weight cuts. [`price_level`](../GMP/Panels/FrozenPrices.lean#L66) identifies the natural number stored at a position with its signed level in the pricing argument. [`admissible`](../GMP/Panels/FrozenSupport.lean#L90) brings the chosen original pairs, consumed sources and auxiliary pairs under the same price count. In a tight exchange each matching term must cross every positive cut once. This is a statement about each term *before* taking the sum modulo two. The same argument applies to local cofactors at the target level.

## 4. Turning a column into a path

For a shell $H$ and a local choice $Q$, [`h.zone`](../GMP/Panels/FrozenZone.lean#L23) is the odd set of positions used before deletion. [`h.target`](../GMP/Panels/FrozenTight.lean#L23) is $p_H+|Q|$. A test edge incident to the deleted position $z$ gives slack $p_H+|Q|-f_z$. At level $f_z=p_H+|Q|$ a nonzero projected coefficient supplies the [`Witness`](../GMP/Panels/FrozenWitness.lean#L20) used in the child count. [`project_child`](../GMP/Panels/FrozenChild.lean#L79) factors the matching sum at that edge.

The path to a scanned $x$ realizes a particular local choice [`h.active`](../GMP/Panels/FrozenLines.lean#L26). [`Arm.unique`](../GMP/Panels/FrozenArmFull.lean#L54) and [`Arm.upper`](../GMP/Panels/FrozenArmFull.lean#L57) account for all auxiliary pairs omitted by the path. The first proves uniqueness of the matching after deleting $x$. The second bounds the rank of any other exposed scanned position. Together they give a triangular array at each height, with ones on its diagonal. [`Scene.triangular`](../GMP/Panels/RealTriangle.lean#L36) applies this fact to the scan. If a linear test succeeds first at $x$, the earlier coefficients in its realized cofactor contribute zero to that test.

There are two useful statements about an empty child. [`empty_tip`](../GMP/Panels/FrozenVacant.lean#L43) uses the excess of one tip over buds to show that a local deletion must remove a tip. [`forced_tip`](../GMP/Panels/FrozenDormant.lean#L38) adds a true crossing and identifies the split tip and its bud. Keeping these statements separate allows artificial test edges in the induction.

## 5. Why two original labels suffice

At an insertion the old units of the two heads $u,v$ become $u,u+v$ at the new bud and the active head. The transformation is invertible. Its inverse expands an original unit into the labels along a path in the replacement forest. The intersection with a shell and a level is an interval of that path, so it telescopes to at most two units. This observation alone would still cost two labels per *selected* position.

If all cofactors at the target level vanish, the projected sum is zero. Otherwise fix a matching term of one nonzero cofactor there. [The level count](../GMP/Panels/FrozenFold.lean) now gives a total gain of at most two at each level. At the target level a direct selected input position or a contributing bud of an occupied child costs at least one. An occupied child reaching the parent's target costs the entire gain. In that case [`occupied_child`](../GMP/Panels/NoDirect.lean#L71) and the triangular tip equations confine the non-tip contribution to that child. [`bound_names`](../GMP/Panels/TwoNames.lean#L23) and [`two_units`](../GMP/Panels/TwoNames.lean#L53) give the bound on the sum over the entire shell.

For a tight extension whose set of changed pairs contains the current set, if the new terminal enters a descendant $K$, the number of changes outside $K$ but inside $H$ is exactly $p_K-p_H$. If $p_K$ is below the old height, the old selection already occupied $K$ at that height. Hence its old anchor belonged to $K$. [`extension`](../GMP/Panels/ActualPermission.lean#L82) and [`support_allowed`](../GMP/Panels/ActualPermission.lean#L88) apply this argument to future exchanges and to realized columns, respectively. Permissions can shrink without reviving a previously excluded exit.

## 6. Cumulative minors

Each input pair directly at the root gives one record. A maximal shell gives a sequence of steps with a common entrance and one or more alternative exits per step. The extra zero exit carries the same private link as the other copies. Two copies of a step repeat an entrance. Omitting a predecessor isolates an entrance. Thus every invertible cumulative choice uses a prefix of each shell, with the private links forced. Only the last exit determines the local set of pairs.

[The root construction](../GMP/Panels/ActualRoot.lean) proves [`root_contract`](../GMP/Panels/ActualRoot.lean#L94). [`Sheet.Regular.exchange`](../GMP/Panels/SheetExchange.lean#L45) turns a regular cumulative selection with $i\ell$ records and $2i$ sources into a basis exchange of gain $i$. This proof counts changed pairs from the *current* terminal of each prefix. It does not accumulate all of its historical paths.

After elimination, two new source indices force two indices at every complementary level, ending in one pair of central slots. A successful extension is therefore equivalent to a chain of nonsingular $2\times2$ residual minors. [`Bag.next_table`](../GMP/Panels/BagAdvance.lean#L36) gives the numerical update at a successful step. The pivot must refer to the realized exits even if the descent used virtual copies. With one exit varying and its entrance fixed, multilinearity permits an affine expansion. The zero copy makes the sum of coefficients one so that the private link is preserved. For a terminal, the succeeding entrance is absent. The test for that exit is linear and triangular realization applies.

## 7. Descent with delayed liveness tests

[Board.lean](../GMP/Panels/Board.lean) distinguishes `Board.Reach` from `Board.Route`. The first records the part of a descent already chosen from the center. The second is a certificate all the way to two distinct active sources. `Board.Possible` means that a route exists. These predicates implement the two-column recurrence from the proof with formal directions. The procedure never has to specialize indeterminates. The board writes the upper index first, so `B.A i a` tests the column $i$ at the lower row $a$.

The crucial reverse implication is [`Board.Advance.progress`](../GMP/Panels/Advance.lean#L85). If a pair remains possible after a pivot, its two old directions and the two pivot directions were pairwise independent. In the induction step, if all six minors of two columns vanished on the corresponding four old rows, recombining those rows could not produce a nonzero minor. This explains why a failed central query needs no second visit.

A pending index can still be dead. Colors certify equal nonzero columns or supports confined to one lower color. The [front operations](../GMP/Panels/Front.lean) track deletions and merges, with a decreasing measure on a failed attempt. In the special same-shell case [`Bag.mated`](../GMP/Panels/ForcedReach.lean#L58) uses the chosen part of the descent to force the other compared column to be the next entrance. [`Dispatch.PrivateSpec.run`](../GMP/Panels/Private.lean#L119) then justifies excluding the entrance's support color. Provisional entries on those rows cannot affect this search. Individual tests during realization still need the exact residual.

For the computed sweep follow [`Dispatch.Supports.attempt`](../GMP/Panels/Attempt.lean#L37) into [`Commit.Controller.System.pass`](../GMP/Panels/SweepPass.lean#L52). The two ways of invoking the sweep are [`Numeric.ordinary`](../GMP/Panels/Schedule/Run.lean#L39) and [`Numeric.short`](../GMP/Panels/Schedule/Run.lean#L48). The split accommodates the additional descent used at short lengths.

## 8. What exhaustion proves

[`Bag.extend`](../GMP/Panels/FutureRestart.lean#L34), [`Bag.blocked`](../GMP/Panels/FutureRestart.lean#L56) and [`Bag.restart`](../GMP/Panels/FutureRestart.lean#L63) compare the final state of one batch with a hypothetical later tight gain $v$. By the loss identity, the later exchange from the original selection contains the changes of the stopped batch. Existing records can be retained since an added step absorbs the preceding exit into a private link.

After the committed pivots are eliminated, pairing residual edges with mate edges advances a level at every step. There are no cycles. Grouping terms by path pieces isolates $v$ nonsingular extensions, each with two sources. Consecutive private links force every added step of one shell into the same piece. Any piece avoiding closed shells would contradict exhaustion. [`Forecast.bound`](../GMP/Panels/FutureRegular.lean#L45) charges different pieces to distinct closed shells.

[`Bag.law`](../GMP/Panels/Schedule/Outcome.lean#L40) supplies the driver's `TableLaw`. For `ε = false` (rule S), at most $\ell$ shells close per successful extension. For `ε = true` (rule T), closure consumes the central step, so at most one shell closes. After $i$ successes this gives $v\le i\ell$ and $v\le i$, respectively, when the batch stops below its cap. A full batch pays for a restart by reaching its cap. [`Numeric.decoded`](../GMP/Panels/Schedule/Decoded.lean#L55) proves that the final mask realizes this outcome and that its total cost including decoding fits the batch bound.

## 9. Realization and the current basis

The [worked example on nineteen vertices](TwoUpdates.md) replaces an entire terminal path. A discarded pair still supplies one of the two labels in the new cofactor representation. The [numerical check](../examples/two_updates.py) shows that discarding this label would turn one of the required residual identities into a rank-one matrix.

[`word_query`](../GMP/Panels/Word/Service.lean#L334) connects the path stored at an exit to the input labels it selects. [`Decoder.run_spec`](../GMP/Panels/Decoder/Run.lean#L33) and [`Decoder.run_price`](../GMP/Panels/Decoder/Run.lean#L51) use that list, the original tree and the replacement forest to obtain both the cofactor on the selected original labels and a representation of its level projection by two unit names. On a list of size $u$, the bound is a constant times

$$
  (u+1)\bigl(\operatorname{width}(\operatorname{capacity}(n,m))+1\bigr).
$$

[`Decoder.compress_spec`](../GMP/Panels/Decoder/Compress.lean#L37) describes the tree contracted outside the selected tree labels. The bordered off-diagonal block of the cofactor system differs from the small fundamental matrix by one row or column. The null vectors needed for it come from cycles of the nontree labels and cuts of their components. See [`Fragment.null_criterion`](../GMP/Panels/Decoder/Homogeneous.lean#L16) and [`Decoder.generator_spec`](../GMP/Panels/Decoder/Generators.lean#L35). The fixed slots in a realization scan can thus be prepared before varying the candidate. The terminal determines the actual path to decode.

For an exact entry, let $U$ consist of the changed original positions and spent sources. Put $L=K_0[U,U]$. The key functions in [RimProbe.lean](../GMP/Panels/RimProbe.lean) and [Switch.lean](../GMP/Refresh/Switch.lean) correspond to these objects.

| Lean | Mathematical meaning |
| --- | --- |
| [`h.stencil c`](../GMP/Panels/Vector.lean#L42) | Physical vector $s_c$ in the frozen labels |
| [`h.plate l r`](../GMP/Panels/VirtualSignal.lean#L58) | Initial contact $M_{lr}$, including the private links |
| [`B.offset c`](../GMP/Panels/Vector.lean#L66) | Correction $h_c$ on $U$ |
| [`B.vector c`](../GMP/Panels/Vector.lean#L73) | Probe $d_c=(K_0s_c+h_c)[U]$ |
| [`B.K`](../GMP/Panels/Vector.lean#L54) and [`B.current`](../GMP/Refresh/Board.lean#L26) | $K_0[U,U]$ and the current full fundamental table $K'$ |
| [`Refresh.mix B.U s X`](../GMP/Refresh/Switch.lean#L27) | The vector agreeing with $s$ outside $U$ and $X$ on $U$ |

[`Bag.probe`](../GMP/Panels/RimProbe.lean#L49) equates the residual with $M_{lr}+d_l^\top L^{-1}d_r$. The paper evaluates an augmented Pfaffian in two orders. Lean proves the same identity using [`Sheet.Regular.probe`](../GMP/Panels/SheetDual.lean#L46). It suffices to solve the equations on positions with nonzero dual coefficient. [`Bag.equation`](../GMP/Panels/RimEquation.lean#L37) verifies the exposed endpoints, and [the earlier private links](../GMP/Panels/RimEarlier.lean) contribute zero. The inverse is a proof device. [`GMP.Refresh.Swaps.residual`](../GMP/Refresh/Identity.lean#L52) uses the fact that changing the tree swaps the input and output coordinates of the fundamental table on $U$. This gives a formula in terms of $K'$ whose contacts can be evaluated with the ranks of edge tokens in the current tour.

## 10. Sparse corrections and exact asymmetric products

A later exit in an occupied shell must cancel its ordinary contacts to the already chosen interior. The resulting offset can be long. Only its action on solutions of a particular local system matters. [`read_equation`](../GMP/Local/Reader.lean#L24) identifies a coordinate on which to normalize by the old cofactor. Descent through the shell containing the old anchor and the proposed exit leaves at most one additional coordinate. [`TwoKeys.equation`](../GMP/Local/Double.lean#L65) and [`short_gauge`](../GMP/Local/Shorten.lean#L55) explain the two terms. A private entrance immediately following the terminal needs only the first.

In [Version.lean](../GMP/Mutual/Version.lean), `Bag.Version c none X` uses the full offset. A version tagged by a shell replaces the offset by $X$ with a discrepancy localized to that shell. [`Discrepancy.opposite`](../GMP/Mutual/Annihilator.lean#L69) and [`Discrepancy.mixed`](../GMP/Mutual/Annihilator.lean#L88) are the cancellation arguments. [`Version.linear`](../GMP/Mutual/Version.lean#L61) cancels either single discrepancy against an opposite probe. [`Version.both`](../GMP/Mutual/Version.lean#L75) cancels the mixed term when the two shell tags are separated, which includes the case of a full offset on either side. This last premise matters for two unused exits of one shell.

Write $s_l,s_r$ for the two physical vectors and $X,Y$ for the chosen offsets. Put $a=s_l$ off $U$ and zero on $U$, and define $b$ similarly from $s_r$. [`Bag.combined_value`](../GMP/Mutual/Combined.lean#L56) gives the form used by the checked code,

$$
\begin{aligned}
 R_{lr}={}&(a+X)^\top K'(b+Y) \\
 &+ X^\top s_r+s_l^\top Y+M_{lr}+s_l^\top K_0s_r .
\end{aligned}
$$

Follow [`Thick.Joint.chosen`](../GMP/Panels/Thick/Pairing.lean#L213), [`fixed_portion`](../GMP/Panels/Thick/Pairing.lean#L241) and [`exact_pair`](../GMP/Panels/Thick/Pairing.lean#L255). The left offset stays short. When the right argument satisfies the occupied-exit test [`mainExit`](../GMP/Panels/Thick/Terminals.lean#L429), the routine takes the full $Y$. It uses that same $Y$ in **both** $s_l^\top Y$ and $(a+X)^\top K'Y$. The first uses [`interaction_eq`](../GMP/Panels/Thick/Pairing.lean#L110) and the original tree. For the second, each changed label supplies old and current endpoint ranks. Pairing its two old endpoints with its two current endpoints gives four contributions to the [mixed table](../GMP/Panels/Thick/Measure.lean). If $H$ is the shell of the right exit, the product computed by [`Measure.Ready.across`](../GMP/Panels/Thick/Mixed.lean#L459) is built from sums of the form

$$
 \sum_{i\in U\cap H}
       (s_r^\top K_0 e_i)(u^\top K'e_i).
$$

For one left unit $u$, this counts modulo two the changed labels satisfying both the old contact with $s_r$ and the current contact with $u$. Summing the responses for $a$ and $X$ gives the required product. The remaining current term $(a+X)^\top K'b$ uses short vectors directly.

[`Joint.paid`](../GMP/Panels/Thick/Device.lean#L296) and [`Thick.device`](../GMP/Panels/Thick/Device.lean#L335) supply exact single-entry access in the third range. [`Thick.near_device`](../GMP/Panels/Thick/NearDevice.lean#L329) supplies coordinate access for the near ranges. Its [`Transparent`](../GMP/Panels/Thick/Transparent.lean#L33) condition preserves the stored data even outside the domain of the numerical interpretation. In those ranges exact individual entries are recovered from pivot history, so the near coordinate service need not perform the third range's asymmetric query.

### Address and word bounds

[Audit/Thick.lean](../GMP/Audit/Thick.lean) is a separate numerical audit of the array dimensions and counts. Put $N=64\,\operatorname{capacity}(n,m)$. [`linear`](../GMP/Audit/Thick.lean#L33) proves $N\le384(n+m+1)$. [`widths`](../GMP/Audit/Thick.lean#L64) bounds both radix schedules, including the power of the radix by $(8N)^{12}$. [`books`](../GMP/Audit/Thick.lean#L98) bounds the lookup arrays by $N^3$. [`installed`](../GMP/Audit/Thick.lean#L309) bounds the two prefix arrays by $N^4,N^5$ and their counts by $2N^3,4N^3$, respectively. These are logical lengths for sparse addressing. [`Navigation.start_price`](../GMP/Panels/Thick/Calendar.lean#L330) charges the common setup. [`Measure.preprocess`](../GMP/Panels/Thick/Day.lean#L472) charges the state-specific preparation, including the prefix updates. After input reduction $m\le n^4$, so these magnitudes have $O(\log(2n))$ bits.
