# A Deterministic Algorithm for Graphic Matroid Parity

**Kazuki Matoya** · [Paper](paper/paper.pdf) · [Standalone TeX](paper/paper.tex) · [Abstract](paper/abstract.txt) · [Main theorem](GMP.lean#L70) · [Verification](VERIFICATION.md) · [日本語](README.ja.md) · [日本語の証明解説](docs/guide-ja.md) · [図入り PDF](docs/guide-ja.pdf)

[Hexagon 2612.10384](https://hexagonmath.org/2612.10384) · [Guarantees and revision history](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [Compare all 13 papers](https://github.com/tomabou/math/blob/main/hexagon/README.md)

Section 16 identifies the [Lean proof inputs](https://github.com/tomabou/math/tree/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/graphic-matroid-parity) in `tomabou/math` at commit `a9c74f3ff31b`.

To follow the proof offline, download the [English and Japanese proof navigator](docs/proof-paths.html) and open the file in a browser with JavaScript enabled. Start with the seven steps from `GMP.main` to the total time estimate. The [referee guide](docs/Referee.md#trace-the-stored-proof-terms) explains how to check a path in Lean.

The input is an undirected multigraph on $n$ vertices with $2m$ labelled edges grouped into $m$ pairs. Select as many pairs as possible subject to their union being a forest. The answer is an array of $m$ bits in the original label order.

## Theorem 1.1

One deterministic procedure solves every instance in the unit-cost arithmetic and comparison model in time

$$
O\!\left(n+m\sqrt n\,\log(2n)\right).
$$

The program and the constant are fixed before $n$, $m$ and the endpoints. The input is just a vertex count and a flat array of four endpoints per pair. Loops, parallel copies, repeated pairs, isolated vertices and empty selections are allowed. The case $n=0$ necessarily has $m=0$ and takes constant time.

Both counts refer to the original graph. In Algorithm 1 the [first scan](docs/Screen.md) tries labels in reverse order before any simplification. On a miss the [continuation](docs/Timing.md) discards this forest, simplifies the original input in linear time and tries the surviving labels in increasing order.

**[`GMP.main : GMP.MainStatement`](GMP.lean#L70)** proves existence, termination, optimality and the operation bound in one theorem. The [statement](GMP/Solver/Main.lean#L19) quantifies over the unique result of a run, consisting of a mask and the scalar events emitted by that run. The cost is the length of this list. Different optimal masks can exist.

The theorem requires [the execution rules](GMP/Execution/Physical.lean#L51) and [the evaluator](GMP/Execution/Code.lean#L54) to agree on the answer and every event, for every raw input. In particular, a sparse operation must have the trace of its [implementation by ordinary cell accesses](GMP/Execution/Memory.lean#L26) on every backing store. [Every logical table has such a store](GMP/Execution/Backing.lean#L30).

A [cycle](GMP/Cycles.lean#L33) consists of a simple path and a fresh edge occurrence joining its ends. A path of length zero accounts for a loop and one of length one accounts for two parallel edges. [The forest equivalence](GMP/Cycles.lean#L161) gives the criterion used in the proofs. Every nonempty subfamily of the selected occurrences has a vertex of degree one.

- [`GMP.screened`](GMP.lean#L64) fixes a single solver whose [first branch](docs/Screen.md) can be run directly. A successful run gives the complete mask and operation list of the solver.
- [`GMP.observable`](GMP.lean#L96) gives a variant with [four executable tests](docs/Certified.md). For any cutoff $L$ fixed in advance they give the complete result and trace on every input with at most $L$ pairs. On larger graphs they also succeed if either greedy forest spans every component.
- [`GMP.guarded`](GMP.lean#L88) inserts bounds and divisor checks and initializes dense arrays by repeated append. [The translation](GMP/Execution/Append.lean#L24) uses the original language. Its [proof](GMP/Execution/Append.lean#L51) gives the same mask and at most five times the original number of events on every input.
- [`GMP.overhead`](GMP.lean#L92) allows a fixed amount of extra work per visit to the program tree and per recorded operation. The [bound](GMP/Solver/Overhead.lean#L62) keeps the original result and event list.
- [`GMP.unit_literals`](GMP.lean#L102) initializes every index literal from 0 and 1, inserts guards and builds dense arrays incrementally. The [same solver](docs/Constants.md) pays for all three changes and admits a constant charge per structural visit.
- [`GMP.safe_access`](GMP.lean#L106) imposes these restrictions inside the sparse library as well. [Every computed address](docs/Safe.md) for a cell access is within the reservation, even with arbitrary old contents.
- [`GMP.simplified`](GMP.lean#L110) [simplifies before the first scan](docs/Simplified.md). The same run satisfies the original bound and a second bound with only linear work outside the simplified problem.
- [`GMP.compact`](GMP.lean#L119) runs the [four tests after simplification](docs/Compact.md). It proves both time bounds and an exact formula for the same execution. At most $L$ surviving pair types suffice to observe the complete execution regardless of multiplicities.
- [`GMP.adaptive`](GMP.lean#L124) permits [a growing cutoff](docs/Compact.md#a-growing-cutoff). For $k\le L+\lfloor\log_4(1+n+m)\rfloor$ surviving types, the complete execution is observable with a linear bound for each fixed $L$.
- [`GMP.sensitive`](GMP.lean#L129) shows that the [first scan](docs/Locality.md) contributes at least $4m$ scalar loads. If all pairs together form a forest, replacing a single endpoint by the other end of its edge changes the optimal mask.
- [`GMP.scalar`](GMP.lean#L75) presents the same guarantee on multigraphs using the degree-one criterion.
- [`GMP.safeguarded`](GMP.lean#L134) combines [all access checks](docs/Strict.md) with a bound on the very same trace. Its first pass reads all $4m$ input endpoints and reads the length before each access. The resulting $40m$ operations form an ordered subsequence.
- [`GMP.checked`](GMP.lean#L78), [`GMP.primitive_trace`](GMP.lean#L81) and [`GMP.raw`](GMP.lean#L85) state the result in the fixed-record convention used to derive the intermediate inequalities. [`scalar_spec`](GMP/Execution/Scalar.lean#L129) relates both counts on every input, including malformed arrays. The scalar convention counts each field access separately.
- The [separate statement check](scripts/Statement.lean) expands the raw encoding, forest criterion, maximum and bound. It also identifies the checked cost function and the scalar trace with evaluations of the same procedure.

The [program](GMP/Execution/Code.lean#L22) has a finite grammar. Even tuple projections are [explicit syntax](GMP/Execution/Wiring.lean#L18). Neither the [evaluator](GMP/Execution/Code.lean#L54) nor the [realization of the fixed-record procedures](GMP/Execution/Scalar.lean#L19) needs classical choice. See the [guide to index sizes](docs/Indices.md) for the construction costs and numerical bounds of the lookup tables.

The [grouped stars in Section 15](docs/LongRun.md) attain the stated order of growth for one implementation. [The proof](Tests/LongRun.lean#L1292) bounds the number of operations in the same execution from below and above. The lower estimate uses the cost of rebuilding the cluster tree for each long search.

## Why batch augmentations?

On five vertices, give the three pairs $(01,23)$, $(01,12)$ and $(23,34)$ in that order. Increasing-order greedy keeps the first. Replacing it by the other two yields the path $0,1,2,3,4$. This improvement changes three pairs. On this particular input the initial reverse scan already finds the two-pair optimum. Testing several improvements together needs care. In Figure 1 of the paper two exchanges use disjoint rows and work separately, yet their union contains a cycle.

A batch keeps a shortest augmenting path search table. Each success must preserve nonsingularity of the cumulative minor at every level. A projected cofactor uses at most two original edges, so the algorithm can read changing entries from trees. Short and intermediate batches maintain eligible exchanges by different methods. Near $\sqrt n$ they share a coordinate among search lists. The estimates for full and exhausted batches explain why the total cost of the ordered searches has just one logarithm.

## Check the result

From the root of a `tomabou/math` checkout or the unpacked GitHub archive, enter the Lean project once.

```sh
cd graphic-matroid-parity
```

Run all verification commands and examples in this directory, which contains `lean-toolchain`, `lakefile.toml` and `replay.sh`. With [elan](https://lean-lang.org/install/manual/), Bash, Git, curl 7.81 or later, tar, Zstandard and Python 3.11 or later, run

```sh
elan toolchain install "$(cat lean-toolchain)"
python3 -B .github/fetch_pins.py
LEAN_NUM_THREADS=2 bash replay.sh
```

The Python step uses shallow Git checkouts at the locked commits. Omit it to use ordinary Lake clones. See [Reproducing the verification](docs/Reproduce.md) for details.

The initial build needs a network connection, substantial disk space and time. The [verification guide](VERIFICATION.md) describes the checks and resource requirements. Use `bash replay.sh --check-files` for an inventory check alone. Use `bash replay.sh --fresh` for Lean's check of the full import closure, including the pinned dependencies. For both kernel checks, run `bash replay.sh` and `bash replay.sh --fresh`. The default project replay separately checks additional proof terms that share a theorem name.

After a successful build, inspect the theorems in a Lean file.

```lean
import GMP

#print GMP.MainStatement
#print GMP.GraphicCode
#print GMP.Execution.Code
#print GMP.Execution.Code.eval
#print GMP.Execution.Code.Executes
#check GMP.Execution.Code.executes_iff
#check GMP.Execution.Code.terminates
#print GMP.Screen.Guaranteed
#check GMP.Screen.exact_run
#check GMP.Shortcut.small
#check GMP.Shortcut.inspect_cost
#print axioms GMP.observable
#print GMP.GuardedStatement
#print axioms GMP.guarded
#print GMP.UnitLiteralStatement
#print axioms GMP.Execution.Constants.runs
#print axioms GMP.unit_literals
#print axioms GMP.Execution.Code.safe_result
#print axioms GMP.safe_access
#print axioms GMP.simplified
#check GMP.Compact.complete
#print axioms GMP.compact
#print axioms GMP.adaptive
#print axioms GMP.sensitive
#print axioms GMP.safeguarded
#print GMP.ScalarTarget
#print GMP.Target
#print GMP.Solves
#print GMP.Meets
#print GMP.Endpoints.RawTarget
#check GMP.Execution.checked_iff
#check GMP.Instance.forest_iff_no_cycle
#print axioms GMP.Execution.Code.realize
#print axioms GMP.Execution.Code.scalar_spec
#print axioms GMP.main
#print axioms GMP.primitive_trace
#print axioms GMP.raw
```

The [recorded checks](docs/Verification.md) include axiom dependencies, source and object checksums, and the transcripts of both kernel checks. Compare `sha256sum sources.sha256` with the digest in Section 16 of the paper. Use `sha256sum -c sources.sha256` to check individual entries.

The [supplement](docs/Supplement.md) gives the results and commands for replaying the test proofs and independently rebuilding the modules imported from the linear matroid parity library.

## Run an example

Save [the interactive trace](docs/operation-trace.html) and open it in a browser with JavaScript enabled. Inspect the first test one event at a time on eleven inputs. Compare event 343 in examples 4 and 5, or see why the scan in example 3 reaches an optimum yet has to continue. The [reproduction steps](docs/Screen.md#read-the-observed-events) use the archived [inputs](docs/traces/inputs.txt) and [Lean output](docs/traces/events.txt).

```sh
lake env lean --run examples/Screen.lean 5 0 1 2 3 0 1 1 2 2 3 3 4
lake env lean --run examples/Screen.lean 5 2 3 3 4 0 1 1 2 0 1 2 3
lake env lean --run examples/Paper.lean
lake env python3 -B examples/compare_screen.py
```

The first command returns `011 optimal 470` followed by the counts of the nine event kinds. The second reverses the same three pairs. It prints `001 continue 423` and the counts through the branch guard. The full solver would now process the original array. Add `--events` just before the vertex count to print the complete sequence of events up to this point. [Running the first branch](docs/Screen.md) explains both totals and what the example evaluates.

To see a complete execution going beyond the greedy tests, run

```sh
lake env lean --run examples/Certified.lean 5 0 4 1 4 0 1 0 2 1 3 3 4 1 2 2 4
```

Both greedy scans find a single pair. The fourth test finds two. Its output is `0110 optimal 7687 540+833+803+5511`, including all three failed tests. [The proof](Tests/Stopping.lean) exhibits the five circuits that rule out every other solution of size two. The [example guide](docs/Certified.md) includes the corresponding executions on 19 vertices and an independent check of the order of operations.

Run `lake env lean --run examples/Simplified.lean` to [test after simplification](docs/Compact.md). Three copies of the same four pairs with eleven isolated vertices give `011000000000 optimal 15466`. The trace includes all twelve output bits.

Run `lake env lean --run examples/Simplified.lean --compare` to [compare the two cutoffs](docs/Adaptive.md). On the ten-label input the fixed version reaches the continuation after 11,602 events. The adaptive version proves optimality of `0110000000` in 771,427 events, including all 1,024 trials.

The [small-instance program](examples/Paper.lean) uses the full numerical tables of [`GMP.Batch.maximum`](GMP/Batch.lean#L66). It also runs the checked greedy and compression routines separately and prints their charges. The fast result is an existence theorem for the sparse program. Its fixed table sizes can be very large. The [example guide](docs/Examples.md) explains the output and the independent comparison with enumeration.

## From the paper to Lean

The [index of numbered claims](docs/Referee.md) links each claim to the declarations used for Theorem 1.1. If you have the paper open, use the [index by page and Lean name](docs/PaperIndex.md) to jump to the TeX or Lean source. The guides below explain the main proof steps.

| Sections | Question | Guide |
| --- | --- | --- |
| 1, 16 | What does one execution count? | [Typed programs, arrays and trace semantics](docs/Model.md) |
| 2–10 | Which simultaneous exchanges are feasible and how are missed lengths revisited? | [Search paths, exits and cumulative minors](docs/Structure.md) · [Two extensions on 19 vertices](docs/TwoUpdates.md) · [A restart on 99 vertices](docs/Restart.md) · [Tour coordinates and history](docs/Tours.md) |
| 11–12 | How are colors, closed walks and four endpoints maintained? | [Comparison and repair](docs/Comparison.md) |
| 13 | How does the implementation return contacts in the required order? | [Ordered search](docs/Search.md) |
| 14 | What permits a cheaper search near the square root? | [Shared coordinates and short lists](docs/Near.md) |
| 15–16 | Where are the caps and the sum over all lengths proved? | [Uniform time bound and assembly](docs/Timing.md) · [Two caps on 31 vertices](docs/Quota.md) |

All matrix operations, indexing structures and searches in the fast program must be built from the [checked rules](GMP/Time/Checked.lean). The theorem bounds scalar operations. Bit complexity, physical storage, Lean compilation time and the performance of the example executable are outside that bound.

## Attribution

The package pins [Lean](lean-toolchain), [mathlib](lake-manifest.json) and the [Lean development of unweighted linear matroid parity](https://github.com/tomabou/linear_matroid_parity_nr32/tree/e239aabf281d5200566e0c545d35a6824c868acb). The last supplies proofs about search and exchange. The graph procedures and their accounting are developed here. For example, [`FrozenChart.good`](GMP/Panels/FrozenPrices.lean#L38) adapts the proof of [`UMP.HI.Reverse.input_level`](https://github.com/tomabou/linear_matroid_parity_nr32/blob/e239aabf281d5200566e0c545d35a6824c868acb/UMP/HIGradeBalance.lean#L64). Both proofs distinguish labeled positions, pending entrances and unseen positions. Here the argument applies to a frozen search prefix without assuming that the next round succeeds.

The paper credits the earlier typesetting and mathematical sources. OpenAI Codex assisted with the mathematical arguments, Lean formalization, manuscript and checks. For citation details see [CITATION.cff](CITATION.cff). Please include the revision you checked.
