# Where the numbered claims enter the Lean proof

## Reading the index

For a Lean name printed in the paper, use the [index by page](PaperIndex.md). It gives both source locations and distinguishes the library from the separate test files. The [supplementary checks](Supplement.md) explain how to replay the proofs in those files and rebuild the imported UMP and OAI modules from source.

The table indexes all numbered claims of the paper by the facts used for Theorem 1.1. The links open declarations, with long namespace prefixes omitted. “Invariant” marks a formulation restricted to the states or tests needed by the proof. “Policy” marks a procedure with its time bound in the range selected by the algorithm.

**Background from [UMP](../lakefile.toml#L10).** For Lemma 2.1, [`UMP.project_comparison`](https://github.com/tomabou/linear_matroid_parity_nr32/blob/e239aabf281d5200566e0c545d35a6824c868acb/UMP/Projection.lean#L74) and [`UMP.Augment.comparison_bound`](https://github.com/tomabou/linear_matroid_parity_nr32/blob/e239aabf281d5200566e0c545d35a6824c868acb/UMP/AugmentCompare.lean#L93) compare a feasible set with a larger one. The ordered search uses [`execute_frozen`](https://github.com/tomabou/linear_matroid_parity_nr32/blob/e239aabf281d5200566e0c545d35a6824c868acb/UMP/HIFreezeProofJoined.lean#L70) on a completed prefix and [`project_shortest`](https://github.com/tomabou/linear_matroid_parity_nr32/blob/e239aabf281d5200566e0c545d35a6824c868acb/UMP/HIMergeComplete.lean#L76) on a hit. The accounting identity behind Lemma 3.1 is [`Admissible.balance`](https://github.com/tomabou/linear_matroid_parity_nr32/blob/e239aabf281d5200566e0c545d35a6824c868acb/UMP/Frozen.lean#L210). The links below point to the graphic algorithm and its analysis.

**How assumptions disappear.** At distance $\ell=2k+1$, [`Shelf.Provides`](../GMP/Panels/Schedule/Shelf.lean#L460) takes a lower bound, a frozen chart, provenance of its coordinate labels and recorded routes. [`Search.Schedule.Correct`](../GMP/Time/Search/Methods.lean#L21) specifies what the *computed* archive must certify. [`Plant.Working.correct`](../GMP/Time/Search/Interface.lean#L30) relates the sparse search to [`Search.freeze`](../GMP/Search.lean#L50), and [`Shelf.ready_table`](../GMP/Panels/Schedule/Bridge.lean#L25) supplies those data to the selected batch. [`Shelf.solver_of_clients`](../GMP/Panels/Schedule/Bridge.lean#L70) assembles all five branches under [`Mode.Range`](../GMP/Panels/Schedule/Shelf.lean#L331) and [`Capped.limit`](../GMP/Capped/Policy.lean#L19). [`GMP.combine`](../GMP/Solver/Combine.lean#L19) and [`uniform_solver`](../GMP.lean#L59) discharge the remaining program hypotheses. In the batch lemmas `B.days` counts successes, with `false` for S and `true` for T.

**Reading order.** The high-column substitution used in §7 comes from Lemma 14.2 and the following construction, independently of the cost estimate in Proposition 14.1. The structural search facts in §3 use the ordered search specification. Its sparse implementation and cost enter separately in §13.

## Numbered claims

| Paper | What to check | Lean entry points |
|---|---|---|
| 1.1 | The program and constant precede all input quantifiers. The unique result includes the event list whose length is bounded. | [`MainStatement`](../GMP/Solver/Main.lean#L19), [`GMP.main`](../GMP.lean#L70) |
| 2.1 | For feasible tight updates the slack identity is stated with $2L_J$. The solver uses disjoint composition directly. | [`Lower.deficit`](../GMP/Distance.lean#L61), [`Tight.slack_identity`](../GMP/Distance.lean#L91), [`Tight.append`](../GMP/Distance.lean#L113), [`Tight.span`](../GMP/Distance.lean#L133) |
| 2.2 | Among three disjoint shortest gains a subfamily can fail, for every packing, even when all three together work. | [Enumeration](../Tests/Simultaneous.lean#L155), [obstruction](../Tests/Simultaneous.lean#L166), [minimal dimensions](../Tests/Simultaneous.lean#L127) |
| 3.1 | Equality in the counts suffices for each supported matching, even if the determinant vanishes. | [`Exact.tight`](../GMP/Panels/FrozenTight.lean#L64), [`Exact.crossing`](../GMP/Panels/FrozenTight.lean#L75), [`Exact.level`](../GMP/Panels/FrozenTight.lean#L78) |
| 4.1 | Invariant. The active suffix has size $f_x-p$. A cover exists. Rigidity and scan order give triangularity. Sealed positions vanish in ordinary external probes. | [`Arm.unique`](../GMP/Panels/FrozenArmFull.lean#L54), [`Arm.upper`](../GMP/Panels/FrozenArmFull.lean#L57), [`ordinary_sealed`](../GMP/Panels/SignalForm.lean#L81), [`Scene.triangular`](../GMP/Panels/RealTriangle.lean#L36) |
| 5.1 | The two names are counted after projection to the prescribed level and original coordinates. | [`two_units`](../GMP/Panels/TwoNames.lean#L53) |
| 5.2 | Allowed supports for extensions containing the current changes and for realizations of permitted choices. Permissions can only shrink as the height increases through permitted choices. | [`extension`](../GMP/Panels/ActualPermission.lean#L82), [`support_allowed`](../GMP/Panels/ActualPermission.lean#L88), [`Bag.permits_nested`](../GMP/Panels/BagLicence.lean#L55) |
| 6.1 | An enabled regular minor with two sources yields a chain. A permitted chain can be realized, giving a regular update and hence an exchange. | [`Road.minor`](../GMP/Panels/DivideRoad.lean#L61), [`Commit.resolveStack_spec`](../GMP/Panels/Passes.lean#L23), [`Scene.day`](../GMP/Panels/RealDay.lean#L44), [`Day.regular`](../GMP/Panels/DayPivot.lean#L50), [`Sheet.Regular.exchange`](../GMP/Panels/SheetExchange.lean#L45) |
| 6.2 | Worked example of the exit sum and the two minors. | Illustration of 5.1 and 6.1 |
| 7.1 | At each depth, a surviving live position was live and individually independent of each of the two pivot positions. A surviving independent pair was already independent. | [`Direction.spared`](../GMP/Panels/Direction/Progress.lean#L72), [`Direction.live_before`](../GMP/Panels/Direction/Progress.lean#L93), [`Advance.progress`](../GMP/Panels/Advance.lean#L85), [`Direction.possible_iff`](../GMP/Panels/Direction/Palette.lean#L247) |
| 8.1 | Exhaustion bounds future source use by twice the closed count. The future tight set must be feasible. | [`Forecast.bound`](../GMP/Panels/FutureRegular.lean#L45), [`Bag.restart`](../GMP/Panels/FutureRestart.lean#L63) |
| 9.1 | Invariant. For two unused probes at complementary levels, invert on the changed input positions and consumed sources. Rewrite the residual in the new tree coordinates. | [`Bag.probe`](../GMP/Panels/RimProbe.lean#L49), [`Bag.tree_residual`](../GMP/Refresh/Bridge.lean#L52) |
| 9.2 | Under S the supports miss the changed positions. The additive correction retains the initial exception. | [`Admitted.misses`](../GMP/Stable/Silent.lean#L310), [`Admitted.formula`](../GMP/Stable/Silent.lean#L324) |
| 10.1 | Normalize by a top coordinate and bound the remaining levels. | [`two_more`](../GMP/Local/Deletion.lean#L59), [`local_bound`](../GMP/Local/Normalized.lean#L58) |
| 10.2 | On an occupied shell, a fixed original coordinate reads the coefficient of an admissible solution when $f>t$ and $D_J<t+f$. | [`read_exists`](../GMP/Local/ReadName.lean#L59), [`read_equation`](../GMP/Local/Reader.lean#L24), [`read_single`](../GMP/Local/Reader.lean#L33) |
| 10.3 | The replacement preserves the pairing on admissible solutions. For complementary probes localized in distinct maximal shells, the mixed error also vanishes. | [`slot_allowance`](../GMP/Local/Allowance.lean#L69), [`TwoKeys.equation`](../GMP/Local/Double.lean#L65), [`Version.both`](../GMP/Mutual/Version.lean#L75) |
| 11.1 | Digit reduction on occurrences, then the effect of an edit and the meaning of a failed walk search. | [`Shape.lift`](../GMP/Queries/Digit/Guarantee.lean#L71), [`Shape.query`](../GMP/Queries/Digit/Guarantee.lean#L92), [`Net.move_spec`](../GMP/Queries/Net/Search.lean#L89), [`Net.Valid.answer`](../GMP/Queries/Net/Answer.lean#L34) |
| 11.2 | Policy. J2 and J3 use the selected caps. The additional J3 cap enforces $b\ell^2\le n$. | [`Press.two_name_program`](../GMP/Mid/Finish.lean#L55), [`Third.three_name_program`](../GMP.lean#L55), [`Capped.j3_square`](../GMP/Capped/Policy.lean#L80) |
| 12.1 | Policy. H1 under S. Each success adds one pair and a feasible set contains at most $n/2$ pairs. The quota $n+1$ cannot bind. | [`Capped.h1`](../GMP/Capped/Policy.lean#L53), [`Records.directions`](../GMP/Panels/Direction/Geometry.lean#L12), [`Records.short_program`](../GMP/Panels/Direction/Geometry.lean#L16) |
| 12.2 | Noninterlacing implies the bound $3L$ and hence linear storage of interval pairs. | [`Wiring.no_alternation`](../GMP/Tour/Cuts.lean#L93), [`Nested.card`](../GMP/Tour/Chords.lean#L71), [`Anchor.Sized.linear`](../GMP/Queries/Anchor/Chords.lean#L82) |
| 12.3 | Invariant. Transport the signal through one successful day, then transport the cut up to an additive constant. | [`Bag.transfer`](../GMP/Panels/Direction/Overt.lean#L184), [`Bag.transfer_day`](../GMP/Panels/Direction/Overt.lean#L194), [`Bag.move_cut`](../GMP/Panels/Direction/Motion.lean#L183) |
| 12.4 | Invariant. Each permitted pairing satisfies the free-edge, parity and first-distinguishing-level conclusions. A repair certificate survives later successful days in the table. | [`Sound.resolve`](../GMP/Four/Resolved.lean#L73), [`Sound.correct`](../GMP/Four/Once.lean#L37), [`Evidence.transfer`](../GMP/Panels/Direction/Inheritance.lean#L221), [`Evidence.review`](../GMP/Panels/Direction/Inheritance.lean#L291) |
| 13.1 | Invariant. On reduced dimensions, bound the cost of the sparse search and verify its probe, next, freeze and combined calls against the ordered search. | [`Amort.priced`](../GMP/Time/Search/AmortTotal.lean#L205), [`Search.U1.correct`](../GMP/Time/Search.lean#L29), [`Search.Schedule.Correct`](../GMP/Time/Search/Methods.lean#L21) |
| 13.2 | For $x$ born on day $D$, the actual label update excludes old contacts with $f_x+f_y<D$. | [`Motions.safe`](../GMP/Time/Search/MotionActive.lean#L85), [`Physical.merge_safe`](../GMP/Time/Search/Past.lean#L120) |
| 13.3 | Orient the assigned external contact from the higher level. The first such required contact has been sent by its turn whenever that turn lies in the simulated prefix. | [`Low.for_turn`](../GMP/Time/Search/Low.lean#L71), [`High.first`](../GMP/Time/Search/High.lean#L138), [`Mirror.OK.firstSent`](../GMP/Time/Search/MirrorFirst.lean#L392) |
| 13.4 | Count reservations at issue, including pending ones at a stop. | [`Ledger.reservation_bound`](../GMP/Time/Search/Reservations.lean#L77), [`Cert.issued_bound`](../GMP/Time/Search/CertFresh.lean#L302) |
| 14.1 | Policy. Q1′ and Q6 share a coordinate reader. The code checks the branch threshold. | [`Thick.near_device`](../GMP/Panels/Thick/NearDevice.lean#L329), [`Sunrise.tiny_eq`](../GMP/Sunrise/Choice.lean#L55), [`Sunrise.plain_program`](../GMP/Sunrise/Programs.lean#L19), [`Sunrise.packed_program`](../GMP/Sunrise/Programs.lean#L21) |
| 14.2 | Sum the direct chain, invert the substitution and recover an original trial entry. | [`direct_transfer`](../GMP/Common/Direct.lean#L19), [`slab`](../GMP/Common/Bundle.lean#L42), [`invert`](../GMP/Common/Inverse.lean#L38), [`Commit.trial_read`](../GMP/Recover/Payment.lean#L37) |
| 14.3 | Invariant. At one depth, two slots per successful day suffice throughout a single batch history. The values of earlier slots persist on extension of that history. | [`EntryList.joint`](../GMP/Near/Registry/Dispatch.lean#L62), [`EntryList.covers`](../GMP/Near/Registry/Cover.lean#L305), [`EntryList.agree`](../GMP/Near/Registry/Build.lean#L88) |

## Three intermediate steps

* **Lemma 6.1.** [The chain construction](../GMP/Panels/TrialRoad.lean#L67) starts from an enabled regular minor with two sources. [Insertion](../GMP/Panels/BagPush.lean#L35) extends the regular sheet. [The exchange](../GMP/Panels/BagExchange.lean#L36) gives the resulting counts.
* **Theorem 13.1.** For each round limit, [the prefix theorem](../GMP/Time/Search/Observed.lean#L28) gives the stopping state, hit tag and cost bound for the same search call.
* **Lemma 14.2.** [The boundary sum](../GMP/Common/Single.lean#L38) and [the boundary name](../GMP/Common/Single.lean#L26) give (P1). [The corrected reader](../GMP/Recover/Service.lean#L69) uses the resulting addresses to evaluate the original trial.

## Six proof details to check closely

* **Triangular exits.** [The cut at a separator](../GMP/Panels/FragmentSplit.lean#L14) and [the order on an arm](../GMP/Panels/FragmentSplit.lean#L38) control the suffix of the stored path. The [omitted positions](../GMP/Panels/FrozenArmPairs.lean#L47) come in auxiliary pairs whose creation blocks the path avoids. [Restoring them](../GMP/Panels/FrozenArmFull.lean#L46) preserves rigidity and cannot produce a later exposed exit. When applying Lemma 4.1 to realize the chain, take the first permitted copy that passes the current test.
* **Insertions at the same date.** Lemma 5.1 works on the final table with zero-price links contracted. The [identity at each level](../GMP/Panels/FrozenFold.lean#L60) counts the direct original positions and the gains of the children. The [budget and saturation argument](../GMP/Panels/FrozenBudget.lean#L35) leaves at most two names or passes the entire contribution to one child. [Induction](../GMP/Panels/TwoNames.lean#L23) applies after projection and decoding. It never requires a separate crossing equality for each insertion within a date.
* **Permission and local correction.** The [predicate](../GMP/Panels/Permission.lean#L29) is tested on proper descendants. It must hold both for [a future tight extension and for the realized support](../GMP/Panels/ActualPermission.lean#L82). The correction in Lemma 10.3 uses a [single coordinate](../GMP/Local/Reader.lean#L33) for the kernel coefficient and [at most one further slot](../GMP/Local/Allowance.lean#L69). [Using two corrections together](../GMP/Mutual/Version.lean#L75) requires a separate argument.
* **Four occurrences.** The [repair rule](../GMP/Four/Once.lean#L37) supplies a certificate for the new pairing. [Transport through a successful update](../GMP/Panels/Direction/Inheritance.lean#L221) is what allows [exclusion of another repair](../GMP/Four/Once.lean#L42) later in the same table.
* **Pending reservations.** The [injection](../GMP/Time/Search/Reservations.lean#L39) uses three kinds of tickets, one vertex and a binary rank. The [issuance bound](../GMP/Time/Search/CertFresh.lean#L302) applies before the next event has fired. See the [count for a stopped prefix](Search.md#why-the-reservation-bound-suffices).
* **Old terminals.** On a split the [inherited bit](../GMP/Time/Search/MiniIncidence.lean#L22) excludes pairs of jointly inherited occurrences. [New left outlets](../GMP/Time/Search/WireAges.lean#L30) cannot admit an old source. The [route argument](Search.md#old-terminals) distinguishes the uniqueness of a previously chosen route from the possible multiplicity of reports. [The stronger registration theorem](Routes.md) proves uniqueness at birth and stability in the two output arrays. For a legal registration sequence, the arrays determine a unique witness for each contact after identifying identical record copies. The cost counts every copy.

## Closing the argument

For the [example at the end of Section 15](Quota.md), start with [the forest and distance calculation](../Tests/FourStars.lean) and [the two caps](../Tests/Quota.lean). [Every implementation satisfying the table and search laws](../Tests/QuotaRun.lean#L196) makes four full calls at length five, irrespective of the intermediate choices. [One scalar program](../Tests/QuotaScalar.lean#L64) realizes this execution and has the all-input guarantee. [The count](../Tests/QuotaTally.lean#L45) separates a 3,094-event scalar prefix from a continuation whose fixed-record charge is 19,445 plus nine calls. [The full calculation](../Tests/QuotaLedger.lean#L163) includes 31 search rounds.
[`Capped.Laws.tally`](../GMP/Capped.lean#L27) identifies the output and cost of one reduced run. [`Capped.price_bound`](../GMP/Capped/Split.lean#L84) sums the clipped J3 lengths separately and applies [`Time.reduced_bound`](../GMP/Time/Total.lean#L74) to the rest. [`publicSolver_solves`](../GMP/Reduction/Array.lean#L103) restores the input dimensions.

For the continuation, [`scalar_of_target`](../GMP/Solver/Scalar.lean#L23) uses [`Code.realize`](../GMP/Execution/Scalar.lean#L19) and [`Code.scalar_spec`](../GMP/Execution/Scalar.lean#L129) to keep the output and pay a program-dependent constant per fixed-record event. The companion [`Code.ordered`](../GMP/Execution/Scalar.lean#L138) gives the stronger event-by-event correspondence.

The decreasing-order scan on the original graph is already scalar. [`Screen.execution`](../GMP/Screen/Dispatch.lean#L42) specifies the order and cost of dispatch on both branches. [`GMP.screened`](../GMP.lean#L64) supplies a single continuation in [`Screen.Guaranteed`](../GMP/Screen/Verify.lean#L44). On success [`Screen.exact_run`](../GMP/Screen/Dispatch.lean#L58) makes the complete trace independent of the continuation. [`Screen.solve`](../GMP/Screen/Verify.lean#L65) applies [`main_iff`](../GMP/Solver/Main.lean#L32) to express feasibility by absence of a cycle on labelled edge occurrences.

The [implementation rules](../GMP/Execution/Memory.lean) require the events of the three [direct routines](../GMP/Execution/Direct.lean). The [representation lemma](../GMP/Execution/Backing.lean#L30) ensures that each logical table admits a store. [Equivalence of execution and evaluation](../GMP/Execution/Physical.lean#L95) carries these rules into the main statement for all inputs.

The [bound after simplification](Simplified.md) in Section 15 applies to the program that omits the decreasing-order scan and simplifies first. [`GMP.simplified`](../GMP.lean#L110) includes both estimates for one run. The [pair count](../Tests/Density.lean#L86) in Section 1 is attained by [listing all ordered four-tuples](../Tests/Density.lean#L149).

The [exact count of rounds entered](Days.md) uses [requests and returns of the ordered search](../Tests/Days.lean#L505) and connects to the [same output and event sequence](../Tests/Days.lean#L604). The [long-search family](LongRun.md) in Section 15 distinguishes the requested limit from the actual number of rounds. Its [two-sided estimate](../Tests/LongRun.lean#L1292) fixes a single solver on all inputs and proves a lower bound for its initialization schedule on that family.

## Supplementary checks for Section 16

The [combined translation](../GMP/Execution/Append.lean#L51) keeps divisors nonzero and ordinary accesses in bounds on every input. It also [initializes each dense array by scalar appends](../GMP/Execution/Initialize.lean#L73), paying for a fresh name and changes of length. [`GMP.guarded`](../GMP.lean#L88) incorporates both changes. [The sparse simulation](../GMP/Execution/GuardedTable.lean#L70) includes reservation and the entire request sequence on arbitrary initial cells. Both estimates allow a factor of five. [The resulting theorem](../GMP.lean#L88) has the same graph input and time bound.

[Exact prices](../GMP/Screen/Exact.lean#L224) and [counts by operation](../Tests/Profile.lean#L573) apply to the original scan through dispatch. On [one order](../Tests/Nineteen.lean#L393) of the [19-vertex input](TwoUpdates.md) the scan finds the optimum of eight pairs. In [the reverse order](../Tests/Nineteen.lean#L409) it finds six. Both scans fail the stopping test. [Its output theorem](../Tests/Nineteen.lean#L493) gives the final masks of one solver and its continuation for two input orders. These masks follow from uniqueness. No exhaustive execution of the large tables is needed to deduce them.

In the [four-pair example on nine vertices](Examples.md#when-an-optimal-first-pass-still-triggers-the-search), the [distance equality and two endpoint conditions](../Tests/Nine.lean#L59) hold for an infeasible candidate. The [same input in the uniform solver](../Tests/NineSchedule.lean#L176) gives a 599-event prefix. The table at $\ell=\sqrt n=3$ falls short of its cap, the probe misses, and the unrestricted search stops. There are three calls in all. The lemmas on [rounds](../Tests/NineSchedule.lean#L136) and [call costs](../Tests/NineSchedule.lean#L195) use the installed search and its implementation laws.

In Section 16 the [additional stopping tests](Certified.md) can settle examples missed by the original test. [Composition](../GMP/Shortcut/Verify.lean) keeps one uniform continuation. On a hit, the [stage traces](../GMP/Shortcut/Readout.lean#L55) concatenate to the entire event list and their lengths sum to the total cost. [On a miss](../GMP/Shortcut/Readout.lean#L47) the continuation's events follow them. For each fixed cutoff $L$, [every input with at most $L$ pairs](../GMP/Shortcut/Full.lean#L50) is covered. The first three tests suffice for [both orders on 19 vertices](../Tests/Nineteen.lean#L606). The [five-vertex example](../Tests/Stopping.lean#L108) reaches the fourth test at cutoffs 8 and 3.

The [permutation theorem](../Tests/VertexNames.lean#L54) concerns the same event classes for each of the four tests, including the dispatch. The identity of the arguments to a later continuation depends on the original array.

[Testing after simplification](Compact.md) in Section 16 moves the stopping tests inside the reduction. The [exact wrapper bound](../GMP/Stable/Price.lean#L49), its [equality cases](../GMP/Stable/Price.lean#L70) and the [decomposition of the resumed execution](../GMP/Stable/Miss.lean#L96) concern the original label order. [`GMP.compact`](../GMP.lean#L119) uses these counts for all input sizes. The [two-cutoff regression](../Tests/Cutover.lean) checks the ordered events on the repeated example.

## A finite calculation in the two-coordinate argument

[The seven-vertex regression](../Tests/Crossed.lean) computes the table after two insertions. The set of three nonzero [local positions](../Tests/Crossed.lean#L280) includes an auxiliary position. The [decoded support](../Tests/Crossed.lean#L308) has only two original labels. The proof checks the [sixteen local selections](../Tests/Crossed.lean#L375) and [two-label bound](../Tests/Crossed.lean#L383) for this instance. [An independent calculation](../examples/crossed.py) also checks the augmented matching. The general result uses the structural argument indexed above.

## Why one correction can stay full

The [thirteen-vertex calculation in Section 10](../Tests/Correction.lean) checks an entry between two exits of the same maximal shell. With thirteen disjoint copies the parameters give [rule T and a cap of two](../Tests/Correction.lean#L144). The first success leaves the relevant shell open. For the affected copy, the proof computes the [cofactor](../Tests/Correction.lean#L226), [pivots](../Tests/Correction.lean#L236), [direct Schur entry](../Tests/Correction.lean#L246) and [two offsets for each argument](../Tests/Correction.lean#L282).

For each of the three choices of surviving source, [`discrepancy`](../Tests/Correction.lean#L308) gives the four values $0,0,0,1$ in the [order used by the test](../Tests/Correction.lean#L301). Only shortening both offsets changes the answer. The example concerns the entry itself. The search can avoid asking for it. This independent calculation imports only Lean's `Init`.

## Endpoint and cost checks

In the [connected example in Section 9](Restart.md), [two consecutive shortest gains](../Tests/Nineteen.lean#L1092) both have length seven. The [fixed table computation](../Tests/RestartPivots.lean#L224) checks the remaining 37 records after closure at height four. The [calculation with a fresh table](../Tests/RestartPivots.lean#L255) exhibits a nonsingular pivot at each of the four depths. [The driver cost](../Tests/Seven.lean#L145) assumes the indicated replies and keeps the costs of the calls separate.

For Section 14, [consecutive sizes](../Tests/NearSwitch.lean#L140) can put the very same length and quota on opposite sides of the threshold. [The local table sizes](../Tests/LocalWidth.lean#L130) include intermediate address calculations for the actual plan in either orientation. [The deficit bound and the exact quotient](../Tests/NearCapacity.lean) hold at both sizes. [A single solver](../Tests/NearRun.lean#L79) realizes both branches on the grouped stars. [The fixed-record cost](../Tests/NearRun.lean#L104) includes the empty table and final probe. See [the phase derivation](Near.md#a-phase-that-attains-the-bound).

For Section 16, [`Constants.runs`](../GMP/Constants/Rewrite.lean#L38) places a fixed list of initialization events before the entire original list. [`GMP.unit_literals`](../GMP.lean#L102) adds guards and scalar initialization of dense arrays and permits an extra charge for every structural visit. [The derivation](Constants.md) specifies the uniform bound.

For input-dependent integers, [the size guide](Indices.md) connects the program to bounds on [relation addresses](../Tests/RelationWidth.lean#L89), [the exponents used while reading tags](../Tests/Offsets.lean#L184) and [all three short-list tables](../Tests/LocalWidth.lean#L130).

[`GMP.safe_access`](../GMP.lean#L106) requires a domain proof on each concrete call. [`Code.safe_result`](../GMP/Bounded/Program.lean#L99) compares the event lists across implementations. For a fixed program the [guarded sparse implementation](../GMP/Bounded/Charge.lean#L21) uses at most $3/2$ times the ordinary event count. [The exact costs for three consecutive calls](../Tests/Bounded.lean#L65) include separate range checks for the write and the read.

[A support argument](Locality.md) derives the scalar cost of observing a vector. [The certificate criterion](../GMP/Locality/Inputs.lean#L67) characterizes the positions needed to preserve a chosen optimum at fixed dimensions. The [load bounds](../GMP/Locality/Bounds.lean#L15) for the two implementations assume a typed layout and correctness on every input at the given dimensions. For a successful compact or adaptive probe, the [corresponding bounds](../GMP/Locality/Bounds.lean#L54) include the work of simplification. For the first scan, [the sublist statement](../GMP/Locality/Solution.lean) needs no extra layout hypothesis on the continuation.

[`GMP.safeguarded`](../GMP.lean#L134) checks all array accesses and prepares index constants on the same run that reads the $4m$ endpoints. The [guarded reader](../Tests/GuardedReads.lean#L18) supplies the four values in order. [The handoff lemma](../Tests/GuardedReads.lean#L36) identifies the input to the two-edge trial. [The exact trace calculation](Strict.md) separates the $4m$ length reads from the $4m$ endpoint reads.

## Trace the stored proof terms

Download the [bilingual proof navigator](proof-paths.html) and open it locally in a browser with JavaScript enabled. It works offline. Pick a starting theorem and search by section, declaration, filename or phrase in either language. Select a step to read the Lean source at that location. Generated names without their own range show the enclosing declaration. For the UMP dependency the page lists the source location. Short descriptions in the page are reading aids. Read the linked theorem in its namespace for the full hypotheses.

The navigator covers 186 targets and six starting theorems. It gives one shortest path for each of the 786 pairs connected through stored values. For the remaining 330 pairs neither traversal below found a path. The page reproduces a fixed snapshot of the Lean output. It does not run the kernel.

Start with the [six-column table](reach.tsv) or the [seven-step path to the running-time bound](price.tsv). For example, read the latter from `GMP.main` down to `GMP.Capped.price_bound`. The first three steps fix the screened solver, the batch programs and the subroutine for the third range. The last four pass through the common implementation to the total cost.

After building `GMP`, use [Reach.lean](../scripts/Reach.lean) to repeat both computations in Lean’s imported environment. The following commands run from the project root. They use `cmp` from GNU Diffutils on Linux and leave the two new tables in a temporary directory.

```sh
(
set -eu
out=$(mktemp -d)
printf 'Comparison directory %s\n' "$out"
lake env lean --run scripts/Reach.lean > "$out/reach.tsv"
cmp "$out/reach.tsv" docs/reach.tsv
lake env lean --run scripts/Reach.lean --path GMP.main GMP.Capped.price_bound > "$out/price.tsv"
cmp "$out/price.tsv" docs/price.tsv
lake env lean --run scripts/Reach.lean --from GMP.safeguarded GMP.Execution.Strict.paid GMP.safe_access
)
```

The six columns start from `GMP.main`, `simplified`, `safe_access`, `adaptive`, `sensitive` and `safeguarded`. Rows cover the numbered table, the six proof details, selected implementation results and five UMP declarations. Examples 2.2 and 6.2 illustrate earlier results. Test modules lie outside the search.

* `B2` means a shortest path through stored values takes two edges. Proof terms count as values, including binder annotations and implicit arguments. For example, `GMP.safeguarded` uses `GMP.Execution.Strict.solve`, whose proof cites `GMP.Execution.Strict.paid`.
* `D2` means there is no chain through values alone. A shortest path allowing declaration types and Lean’s inductive metadata takes two edges.
* `-` means neither traversal found a path staying in modules under `GMP` and `UMP`. Unknown and out-of-scope names are errors.

For instance, the last command gives `B2` for `GMP.Execution.Strict.paid` and `-` for `GMP.safe_access`. The proof of `GMP.safeguarded` does not call `GMP.safe_access`. Nevertheless, [`GMP.Execution.Strict.Statement.safe`](../GMP/Strict/Solver.lean#L49) applied to `GMP.safeguarded` proves the same conclusion as `GMP.safe_access`.

The path command prints a shortest witness in the indicated class, with the incoming edge and Lean’s recorded module at each step. The search follows the selected binding, including private and generated names. For repeated names the module recorded for the name can differ from the one supplying the retained proof. A path shows syntactic occurrence. Proof necessity, runtime execution and the axiom audit are separate questions.

### Examples from the reference table

Each numbered row with a library declaration has a path from `GMP.main`. Of the 81 distinct linked library declarations in these rows, 80 occur through stored values. These counts omit the test modules, including the separate proofs for Example 2.2. The companion identity `Tight.slack_identity` restates the slack calculation. The solver uses `Tight.append` for disjoint composition and `Tight.span` for the span bound.

Two of the six proof details also link convenient consequences. The proof transports each repair through `Evidence.persists` and `Evidence.transfer`, then checks `Evidence.review`. The statement `Scene.once` gives the corresponding abstract exclusion. For new left outlets, `Outlets.fork` uses `inheritedOut.live` to propagate the age condition. The separate statement `old_blocked` expresses the exclusion for an old source.

The seven edges from `GMP.main` to the price bound run through `screened`, `uniform_solver`, `combine`, `Shelf.solver_of_clients`, `Capped.solves` and `Capped.reduced_bound`. All six columns reach `Capped.price_bound` and all five cited UMP results. The dense comparison solver `GMP.Batch.maximum` has no path from any of these entry points within the two module families.
