# A Deterministic Strongly Polynomial Algorithm for Weighted Linear Delta-Matroid Intersection

[All papers](../README.md) · Run project commands from `weighted-linear-delta-matroid-intersection/`.

*Strong polynomiality refers to the number of unit-cost arithmetic and comparison operations. The bound is independent of weight magnitudes.*

**Kazuki Matoya** · [Repository](.) · [Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Main theorem](LDMI/Main.lean#L22) · [Axiom audit](Audit.lean) · [日本語](README.ja.md) · [Verification record](VERIFICATION.md)

[Hexagon 2612.04675](https://hexagonmath.org/2612.04675) · [Guarantees and revision history](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [Compare all 16 papers](../hexagon/README.md)

Given two alternating matrices with twists and private indices, the algorithm finds a maximum-weight common feasible set **and both projection witnesses**, or reports infeasibility. The two matrices use a common field of arbitrary characteristic. Weights can be signed, zero or tied.

[`LDMI.weighted_ldmi`](LDMI/Main.lean#L22) gives a deterministic algorithm with **$O(N^5)$ operations** and **$O(N^3)$ words including the input** in a unit-cost arithmetic and comparison model. Here $N=n+x+y+1$, where $n$ is the public ground-set size and $x,y$ are the two private ground-set sizes.

## Verify the proof

Install Git and [elan](https://lean-lang.org/install/manual/). From the root of a fresh checkout, run the following command in Bash.

```sh
bash scripts/verify.sh
```

The [script](scripts/verify.sh) downloads cached builds of the imported mathlib modules and their dependencies. The first run needs network access. Use `bash scripts/verify.sh --no-cache` to skip this download. Building mathlib from source can take much longer.

The project pins [Lean 4.28.0](lean-toolchain) and [mathlib v4.28.0](lake-manifest.json) at `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Keep the manifest when reproducing the paper.

| Check | What to inspect |
|---|---|
| `lake build` | Builds [`LDMI`](LDMI.lean) through the main theorem. Checking [uniform control](LDMI/Uniform.lean#L16) can take time because the kernel reduces a large control tree. |
| [`Audit.lean`](Audit.lean) | Prints the theorem type, the term for `commonControl` and axiom dependencies. The check fails if the main theorem uses an axiom outside `propext`, `Classical.choice` and `Quot.sound`. |
| [`Checks.lean`](Checks.lean) | Proves examples for characteristic two, incompatible twists and a sign change that switches both witnesses. Evaluates the empty instance over the rationals. |
| Kernel replay | Rechecks the root module and the 165 modules in [LDMI/](LDMI/) from their respective import environments. |

**Memory use during replay.** Lean 4.28 interprets the target `LDMI` as a prefix. A single invocation covering the whole library can exhaust memory. The script sets `LEAN_NUM_THREADS=1` for replay and splits the 166 modules into three parts.

1. It checks that [LDMI.lean](LDMI.lean) contains only `import LDMI.Main`, then uses LeanChecker’s `replayFromImports` in a temporary Lean file to replay the root alone.
2. It runs `lake env leanchecker -v LDMI.Uniform` separately for the large definitional equality.
3. It passes the remaining 164 module names to `leanchecker` in groups of at most eight.

The two standalone check files import the library. Neither is imported by the theorem. To inspect the interface in your own Lean file, use

```lean
import LDMI

#check LDMI.weighted_ldmi
#check LDMI.solver
#print axioms LDMI.weighted_ldmi
```

[Run a one-element example](VERIFICATION.md#one-public-index) with `bash scripts/example.sh full` after building. The table shows how changing the two twists changes the result.

## Input, output and model

[`Input.Feasible`](LDMI/Input.lean#L29) specifies feasibility using principal determinants. Let $E$ be the public ground set, $X_1,X_2$ the two private sets, $A_i$ the alternating matrices on $E\sqcup X_i$, and $T_i$ their twists. Each side uses its own witness $Z_i\subseteq X_i$. The common public set $X\subseteq E$ must satisfy

$$
\det A_i[(X\sqcup Z_i)\mathbin{\triangle} T_i]\ne 0
\quad (i=1,2).
$$

The representation field $K$ comes with an exact [zero test](LDMI/Interface.lean). In characteristic two the matrices must be symmetric with zero diagonal. The weights lie in a separate ordered field $W$. Only weight arithmetic uses halving.

For alternating inputs [`Input.Spec`](LDMI/Input.lean#L35) characterizes both outcomes.

- `some (X, Z₁, Z₂)` gives a feasible triple maximizing the sum of weights on $X$. An empty $X$ is a valid success.
- `none` means that no feasible triple exists.

For example, take a single public element and one private element per side. On each side take the alternating matrix with $A_{12}=1$ and an empty twist. Each side must select both elements or neither. A positive weight selects the public element and both witnesses. A negative weight gives a successful empty triple. [The example in Lean](Checks.lean) derives these outcomes from the main theorem.

The theorem gives a unique finite execution and resource bounds even without the alternation hypothesis. Its correctness implication requires alternation. The same execution determines the answer, the ordered trace of events and the space bound.

| Quantity in [the theorem](LDMI/Main.lean#L22) | Upper bound |
|---|---:|
| Length of the operation trace | $1{,}500{,}000\,(312N)^5$ |
| Input words plus peak temporary allocation | $1{,}500{,}028\,(312N)^3$ |
| Syntax nodes including both arms of a branch | $1{,}500{,}000$ |
| Length of one scan or tabulation | $312N$ |

The bounds use the [program syntax](LDMI/Machine.lean), [events](LDMI/Events.lean) and [execution rules](LDMI/Execution.lean) defined here. Arithmetic, comparisons, index operations and access to stored scalar or reference slots have unit cost. The trace is a mathematical observation. The algorithm cannot read it. The theorem makes no claim about bit complexity, fixed-width machine words, wall-clock time or the heap of the Lean evaluator.

## Reading the proof

Start with [`solver`](LDMI/Interface.lean#L40). Its code comes from [`program`](LDMI/Compile.lean), indexed by the same function `compute` whose correctness is established by [`compute_spec`](LDMI/Compile.lean#L56). The table links the mathematical argument to the programs that carry the cost bounds.

| Part of the argument | Mathematical proof | Program |
|---|---|---|
| Principal minors and pivots | [Det](LDMI/Det.lean), [Support](LDMI/Support.lean#L65), [Pivot](LDMI/Pivot.lean) | [MatrixCode](LDMI/MatrixCode.lean), [PPTCode](LDMI/PPTCode.lean) |
| Signed weights, twists and witnesses | [Input](LDMI/Input.lean#L63), [Leaves](LDMI/Leaves.lean), [Reduction](LDMI/Reduction.lean), [Lift](LDMI/Lift.lean) | [InputCode](LDMI/InputCode.lean), [LeavesCode](LDMI/LeavesCode.lean), [LabelsCode](LDMI/LabelsCode.lean) |
| Pair costs, required vertices and optimality | [Bank](LDMI/Bank.lean), [Parity](LDMI/Parity.lean#L175), [Solve](LDMI/Solve.lean#L69) | [Grid](LDMI/Grid.lean), [SolveCode](LDMI/SolveCode.lean) |
| Search and dual updates | [Search](LDMI/Search.lean), [Play](LDMI/Play.lean), [Minimum](LDMI/Minimum.lean) | [SearchCode](LDMI/SearchCode.lean), [TickCode](LDMI/TickCode.lean), [WidthCode](LDMI/WidthCode.lean) |
| Augmentation, splitting and repair | [Boost](LDMI/Boost.lean), [Augment](LDMI/Augment.lean), [Repair](LDMI/Repair.lean) | [AugmentCode](LDMI/AugmentCode.lean), [SplitCode](LDMI/SplitCode.lean), [RepairCode](LDMI/RepairCode.lean) |
| Global search and rebuilding | [Advance](LDMI/Advance.lean#L60), [Interval](LDMI/Interval.lean#L66), [Allowance](LDMI/Allowance.lean), [Rebuild](LDMI/Rebuild.lean#L92) | [RoundsCode](LDMI/RoundsCode.lean) |

The [control tree](LDMI/Control.lean) retains instructions, Boolean literals, both branches, index tags and loop-length expressions. [`commonControl`](LDMI/Uniform.lean#L16) fixes this tree before the fields and dimensions are chosen. [`Code.total` and `Code.limits`](LDMI/Interpreter.lean#L120) establish unique execution, agreement with the program's value function and upper bounds. [`Code.run_eq`](LDMI/Run.lean#L37) identifies the result of the evaluator that omits the trace with the summary of this execution.

## Identifying the paper's proof snapshot

[PROOF-SHA256SUMS](PROOF-SHA256SUMS) lists the 168 Lean files and three build inputs in relative-path order. Its SHA-256 digest is

```text
de9b1f38e2cff7d233f223b7fd26a077516481d123860f9a2110341f7c166604
```

On Linux, compare the first command's output with the digest in the paper and use the second command to check each file.

```sh
sha256sum PROOF-SHA256SUMS
sha256sum -c PROOF-SHA256SUMS
```

The manifest excludes the paper, documentation and verification scripts. Use [CITATION.cff](CITATION.cff) to cite the formalization and include the commit you checked.
