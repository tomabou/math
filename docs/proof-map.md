# From the paper to Lean

**A Strongly Polynomial Las Vegas Algorithm for Weighted Matching in General Graphs**

[English manuscript](../paper/main.pdf) · [日本語論文](../paper/main-ja.pdf) · [Statement and definitions](../Statement.txt) · [Reproduction](../README.md)

Section numbers are shared by both editions. Some Japanese source comments refer to the numbering of an earlier proof outline. Use the module names and declarations below to locate a proof.

## Reading the result from the top down

1. [`GM.main`](../GeneralMatching/Main.lean#L37) fixes a plan `p`, a minimum table depth `H` and positive constants `C` and `K` for each $\varepsilon>0$. [`GM.program`](../GeneralMatching/Program.lean#L15-L20) includes the concrete augmenting search. [`GM.StronglyPolynomial`](../GeneralMatching/Main.lean#L18-L32) gives five guarantees about this same program.
2. The `execution` field is [`GM.Guarantee`](../GeneralMatching/Fresh/Guarantee.lean#L17). It quantifies over graphs, initial workspaces and random bit streams. One evaluation produces the output, final state and operation count $T$. [`GM.Correct`](../GeneralMatching/Problem.lean) specifies both optimization problems. The final inequality in `GM.Guarantee` takes the uniform average over all pairs of finite prefixes.
3. [`GM.Fresh.combine`](../GeneralMatching/Fresh/Guarantee.lean) combines the two normalized calls with input reduction. [`GM.Fresh.certify`](../GeneralMatching/Fresh/Bound.lean) includes the cost of creating each random table. [`GM.Cleanup.parameters` and `local_spec`](../GeneralMatching/Core/Link.lean) supply parameters and a common budget for initialization, a trial and finishing. [`GM.attempt_spec`](../GeneralMatching/Step/Run.lean) verifies one trial. [`GM.Driver.run_spec`](../GeneralMatching/Driver/Loop.lean) verifies one augmentation.
4. Sections 8.4 and 9 establish the other four fields. `edgeBound` bounds $T$ in terms of the input edge count alone. `trace` controls the length and order of the arithmetic record for every real input. `intermediate` and `output` give bit-length bounds for rational inputs.

## Main argument

The introduction and overview use small examples to explain the mathematics. The links for Section 2 lead to the general results behind those examples. The complete specification begins in Section 3.

| Paper | Question checked | Entry points |
| --- | --- | --- |
| §2.1 | Why can both objectives use one procedure? | [Scores and reduction](../GeneralMatching/Reduction.lean) · [Two copies](../GeneralMatching/Double.lean) |
| §§2.2–2.4 | What do the forest and the marks certify? | [Dual bound](../GeneralMatching/Forest/Dual.lean) · [Simultaneous reservations](../GeneralMatching/Assign/Room.lean) · [One successful update](../GeneralMatching/Progress/Success.lean) |
| §§2.5–2.6 | Why is the threshold a square root, and what happens on rejection? | [Phases](../GeneralMatching/Phases.lean) · [Schedule](../GeneralMatching/Schedule.lean) · [Cost](../GeneralMatching/ScheduleBound.lean) |
| §§1–3 | What is an input and what is a correct answer? | [Graph, matching, optimality](../GeneralMatching/Problem.lean) · [Growth rates](../GeneralMatching/Growth.lean) |
| §3.2 | Where do value and time come from? | [Pure evaluator](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/WeightedMatching/Code.lean) · [Stateful evaluator](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/WeightedMatching/RAM/Code.lean) |
| §3.3 | Why do the reduced solutions solve the original problems? | [Doubling](../GeneralMatching/Double.lean) · [Normalization](../GeneralMatching/Normalize.lean) · [Reduction](../GeneralMatching/Reduction.lean) |
| §3.4 | How are inactive rows, successful trials and rejections handled? | [Control and loop](../GeneralMatching/Schedule.lean) · [Program](../GeneralMatching/Fresh/Program.lean) |
| §4.1 | Why does a fully covered forest certify optimality? | [Odd-cut bound and `Realizes.cheapest`](../GeneralMatching/Forest/Dual.lean) · [Expansion](../GeneralMatching/Restore/Lift.lean) |
| §4.2 | How is the tight-edge record tested and decomposed? | [Test](../GeneralMatching/Peeling/Result.lean) · [Test cost](../GeneralMatching/Peeling/Code.lean) · [Partition](../GeneralMatching/Grouping/Partition.lean) |
| §§4.3–4.4 | Which reservations can coexist? Which marks survive? | [Capacity](../GeneralMatching/Assign/Room.lean) · [Exchange](../GeneralMatching/Assign/Exchange.lean) · [Cut bounds](../GeneralMatching/Marks/Cuts.lean) · [Selection](../GeneralMatching/Marks/Code.lean) |
| §§5.1–5.3 | How does a price update turn into directed transportation? | [Constraints](../GeneralMatching/Update/Constraints.lean) · [Objective](../GeneralMatching/Update/Objective.lean) · [Signed copies](../GeneralMatching/Twin/Model.lean) · [Duality](../GeneralMatching/Twin/Dual.lean) |
| §§5.4–5.5 | What do the flow and the normalized decreases certify? | [Multipliers](../GeneralMatching/Update/Multipliers.lean) · [Normalization](../GeneralMatching/Update/Normalize.lean) · [Formula](../GeneralMatching/Update/Formula.lean) |
| §§6.1–6.3 | Why does the deficiency fall or the total number of marks increase? | [Parts](../GeneralMatching/Progress/Parts.lean) · [Loss](../GeneralMatching/Progress/Deficit.lean) · [First estimate](../GeneralMatching/Progress/First.lean) · [Second estimate](../GeneralMatching/Progress/Second.lean) · [Combined step](../GeneralMatching/Progress/Success.lean) |
| §6.4 | How many trials suffice on a path without rejection? | [Phase widths and fuel](../GeneralMatching/Phases.lean) · [Amortization](../GeneralMatching/Amortized.lean) |
| §7 | How many values of one random coordinate can cause a rejection? | [Slopes](../GeneralMatching/Param/Slope.lean) · [Few observations](../GeneralMatching/Perturb/Few.lean) · [Critical events](../GeneralMatching/Perturb/Critical.lean) · [Counting](../GeneralMatching/Isolation.lean) · [Trial](../GeneralMatching/Perturb/Trial.lean) |
| §8.1 | How are initial, trial and final operation counts combined? | [Trial](../GeneralMatching/Step/Run.lean) · [Budget](../GeneralMatching/Core/Kernel.lean) · [Loop costs](../GeneralMatching/ScheduleBound.lean) |
| §8.2 | How are the finite prefixes read and averaged? | [Shape](../GeneralMatching/Fresh/Shape.lean) · [Bit reads](../GeneralMatching/Fresh/Read.lean) · [Prefix bijection](../GeneralMatching/Fresh/Prefix.lean) · [Preparation](../GeneralMatching/Fresh/Prepare.lean) · [Row averages](../GeneralMatching/Average.lean) |
| §8.3 | Why are the initial workspace and unread suffixes irrelevant? | [Independence](../GeneralMatching/Fresh/Execute.lean) · [Combination](../GeneralMatching/Fresh/Guarantee.lean) |

## Section 9. Strong polynomiality

Section 8.4 supplies the bound in terms of the number of edges. Lemma 9.1 relates the number and order of trace entries to the run. The rank rules in Sections 9.2 and 9.3 lead to the certificate in Lemma 9.2. Section 9.5 converts this into binary lengths.

| Question checked | Lean entry points |
| --- | --- |
| How can one program satisfy all three operation bounds? | [`tenth`](../GeneralMatching/Bits/Timing.lean#L71) · [`tune`](../GeneralMatching/Bits/Timing.lean#L87) |
| What is the binary length $B$ of a rational input? | [`RationalGraph`, `embed`, `inputBits`, `bitLength`](../GeneralMatching/Bits/Length/Input.lean#L16-L33) · [Field widths in the dependency](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/BitBound/Input.lean#L15-L20) |
| Which numbers occur in a trace? Why at most $3T$ entries? | [`Op.scalars`, `Code.trace`, `Cmd.trace`](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/BitBound/Trace.lean#L15-L87) · [`Cmd.trace_length`](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/BitBound/Traffic.lean#L71-L72) |
| Why does one choice of initial workspace suffice? | [Preprocessing and recovery](../GeneralMatching/Bits/Invariance/Double.lean) · [Both calls](../GeneralMatching/Bits/Invariance/Reduction.lean) · [Random-bit reads](../GeneralMatching/Bits/Invariance/Fresh.lean) · [`program_trace_cut`](../GeneralMatching/Bits/Invariance.lean#L29) |
| Where is arithmetic safety checked for the general-graph program? | [`Certificate` and `certified`](../GeneralMatching/Bits/Certificate.lean) · [`SafeM`](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/BitBound/Travel.lean#L41-L45) · [Common denominators](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/BitBound/Window.lean) |
| How do bounds in terms of $T$ become bounds in terms of $B$? | [`measure`](../GeneralMatching/Bits/Length/Measure.lean#L30) · [`powers`](../GeneralMatching/Bits/Length/Measure.lean#L58) · [`uniform`](../GeneralMatching/Bits/Length/Measure.lean#L84) · [`LengthBound` and `length_bound`](../GeneralMatching/Bits/Length/Trace.lean#L19) |
| Are the original answers exact over the rationals? How large are they? | [`CorrectQ` and `rational_answers`](../GeneralMatching/Bits/Length/Answer.lean) · [`outputBits` and `answer_bound`](../GeneralMatching/Bits/Length.lean) |

**Operation count.** The plan uses $\min(\varepsilon,1/10)$. Each normalized graph has $M\le4m$ edges and $N\le2M$ vertices, even when the original graph has arbitrarily many isolated vertices. The bound with exponent $1+1/10$ therefore gives $T^{10}\le D(m+1)^{21}$ for an integer $D$ fixed before receiving any input. The main theorem enlarges $D$ to $K$ so the same constant covers the length estimates.

**What the trace measures.** It follows the selected branches of the evaluator. Entries include numeric constants, operands and results of index and weight arithmetic, comparison operands, read and write addresses, and loop counters. Moving a reference does not produce a new number. The proof uses [a workspace initialized with zeros and empty cells](../GeneralMatching/Bits/Length/Input.lean#L57-L70) whose cells satisfy the initial arithmetic bounds. Equality of the entire ordered trace transfers the result to every workspace and every extension of the same random prefixes.

**From the trace to bit lengths.** The certificate uses the [stage](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/Near/StageGrades.lean) and [forest](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/Near/Grades.lean) results for the dynamic routines. The bound on the common denominator and magnitude at rank 8 gives $O(X^9)$ bits per number for $X=\max(B+1,T)$. The trace has at most $3T$ entries, so its total length is $O(X^{10})$ with repeated occurrences included. Since $m\le B$, the tenth-power inequality gives $X^{10}\le(D+1)(B+1)^{21}$. The exponent for one entry is $19$ because $21\cdot9\le19\cdot10$. The resulting bounds are $K(B+1)^{19}$ per number and $K(B+1)^{21}$ in total. The two rational answers together use at most $4B$ bits. These estimates concern encoding lengths. The cost model counts exact arithmetic operations and gives no running time in bit operations.

## Appendix A. Transportation

[`GM.Directed.transport`](../GeneralMatching/Directed/Theorem.lean) is the standalone theorem. The general matching program uses the underlying [directed solver](../GeneralMatching/Directed/Main.lean) with its own choice of depth.

| Component | Lean source |
| --- | --- |
| Feasibility, optimality and residual prices | [Feasibility](../GeneralMatching/Directed/Feasibility.lean) · [Optimality](../GeneralMatching/Directed/Optimal.lean) · [Residual network](../GeneralMatching/Directed/Residual.lean) |
| One row per directed arc and two objective coordinates | [Rows](../GeneralMatching/Directed/Model.lean) · [Lexicographic costs](../GeneralMatching/Transport/Lex.lean) · [Two passes](../GeneralMatching/Transport/Pair.lean) |
| Filtering and recovery of an integral optimum | [Fractional certificate](../GeneralMatching/Transport/Fractional.lean) · [Loop](../GeneralMatching/Transport/Loop.lean) · [Thinning](../GeneralMatching/Transport/Thin.lean) · [Leaf elimination](../GeneralMatching/Transport/LeafRun.lean) |
| Normalized prices and cost | [Distances](../GeneralMatching/Directed/Distances.lean) · [Offsets](../GeneralMatching/Directed/Offsets.lean) · [Costed operations](../GeneralMatching/Directed/OffsetCode.lean) · [Size parameter](../GeneralMatching/Directed/Level.lean) |

The dynamic subroutines are imported from [the exact revision pinned by Lake](https://github.com/tomabou/weighted_bipartite_matching_near_linear/tree/1c6e41980bf1ffa188b5c19cb06f74e883855f9b). The proof of [the local bound](../GeneralMatching/Core/Link.lean) checks their premises after choosing the depth. These four files in the dependency provide the relevant interfaces.

- [Scale/Iteration](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/WeightedMatching/Scale/Iteration.lean) sets the iteration bound used by the filter.
- [Engine/Model](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/WeightedMatching/Engine/Model.lean) accounts for queries, reports and dynamic changes.
- [Near/Family](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/Near/Family.lean) defines the fixed plan and its numerical parameters.
- [Near/Account](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/Near/Account.lean) bounds initialization, queries, individual reports and the complete loop.

## Appendix B. One augmenting search

| Component | Lean source |
| --- | --- |
| Alternating forest and dual changes | [Labels](../GeneralMatching/Search/Board.lean) · [Finite event time](../GeneralMatching/Clock/Limit.lean) · [Initialization](../GeneralMatching/Launch/Theorem.lean) |
| Scheduling and discarding contacts | [Price offsets](../GeneralMatching/Alarm/Time.lean) · [Appointments](../GeneralMatching/Alarm/Diary.lean) · [Minimum event](../GeneralMatching/Alarm/Next.lean) · [Stale deletion](../GeneralMatching/Walk/Discard.lean) |
| Ownership and minima | [Representatives](../GeneralMatching/Owner/Heavy.lean) · [Access](../GeneralMatching/Owner/Access.lean) · [Row invariant](../GeneralMatching/Priority/Rows.lean) · [Update cost](../GeneralMatching/Priority/ReviseCode.lean) |
| Events | [Growth](../GeneralMatching/Walk/Enter.lean) · [Simultaneous ascent](../GeneralMatching/Search/Find.lean) · [Contraction](../GeneralMatching/Walk/Contract.lean) · [Expansion](../GeneralMatching/Opening/Theorem.lean) · [Augmentation](../GeneralMatching/Output/Theorem.lean) |
| Termination and operation count | [Potential](../GeneralMatching/Walk/Account.lean) · [Change per step](../GeneralMatching/Walk/Balance.lean) · [Step program](../GeneralMatching/Walk/Works.lean) · [Rank](../GeneralMatching/Driver/Rank.lean) · [Loop](../GeneralMatching/Driver/Loop.lean) · [Finishing](../GeneralMatching/Finish/Cleanup.lean) |

## Appendix C. Independent checks in the project

[Statement.lean](../Statement.lean) prints the theorem and its definitions. [Audit.lean](../Audit.lean) contains 104 `#print axioms` checks. [Replay.lean](../Replay.lean) rechecks logical declarations in the Lean kernel starting from the remaining library imports. The [recorded replay](../Kernel.txt) covers 27,694 declarations from 351 local and 700 imported matching modules. Only `propext`, `Classical.choice` and `Quot.sound` occur as axioms. The separately checked [example](../examples/OneRun.lean) specializes `GM.main` to a single explicit proposition for rational inputs. It also checks the arithmetic trace in Section 9.1, including the returned value, the charge of 13 and the list of bit lengths totaling 40. See [the full check script](../scripts/verify.sh).
