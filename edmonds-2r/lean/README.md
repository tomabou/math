# Checking the costed rank algorithm

[Main theorem](Edmonds.lean) · [Applications of the theorem](UseTheorem.lean) · [Proof and test log](verification.log) · [Paper, §§10 and 13](../paper/main.pdf) · [日本語](README.ja.md)

Use Lean 4.28.0 and the pinned mathlib revision. The [root README](../README.md#recheck-the-proof) gives installation and cache commands. In this directory, `lake build Edmonds` checks the main result and `bash recheck.sh` builds and replays all project modules and runs the tests.

The following additional checks are recorded in the log. After a full build, the first command replays the main theorem and its transitive imports, including library dependencies, from an empty environment. The second checks the two example and test modules.

```sh
LEAN_NUM_THREADS=1 lake env leanchecker --verbose --fresh Edmonds
LEAN_NUM_THREADS=1 lake env leanchecker --verbose UseTheorem RTests
```

## Start at the end

```lean
theorem edmonds_rank_two :
    ∃ c : Indexed.Controllers, c = Indexed.algorithms ∧ Indexed.Specification c :=
  ⟨Indexed.algorithms,rfl,Indexed.realized.spec⟩
```

The namespace is `SymbolicRank`. There is **one fixed tuple of commands**. [RPrograms](RPrograms.lean) constructs it together with a proof of `Realizes`. The private definition `compiled` has a checked body. Lean treats it as opaque so that applying the theorem never requires normalizing the entire program. Its value can be executed. The construction takes no input, dimension, field, pivot, solver, bit bound or proposed answer.

The theorem quantifies over fields with arithmetic and decidable equality. The only comparison on scalars used by the controller is a zero test. For arbitrary sizes $m,n,p$, [`Input m n p F`](Interface.lean) holds a constant $n\times p$ matrix `A` and $m$ variable matrices `B`. The promise `u.rankTwo` means `∀ i, (u.B i).rank ≤ 2`. A supplied grid has a separate injectivity promise. Testing either promise is outside the calling convention.

[`Solves`](Edmonds.lean) applies [`Finishes`](RProof.lean) to the required postcondition. It fixes the initial environment to `dims m n p` and starts with [row-major input sheets](UInput.lean) already present. A supplied grid follows the last sheet. The outcome of `Cmd.run` contains the time, final tape and output. The first word equals [`commRank`](Minors.lean), defined by matrix rank over the fraction field of a multivariate polynomial ring. The entire output must equal [`answerWord`](RInput.lean), including the tags of empty arrays.

If the rank is $r$, the remaining words contain ordered lists of $r$ row indices, $r$ column indices and $m$ labels. [`Certificate.Valid`](ShortPoint.lean) and [`Input.validOverAux`](InputFields.lean) give rank $r$ at the specified point and a nonvanishing minor of order $r$. The rank is always that of the original symbolic matrix. Only the witnessing point may be over an extension.

## How to apply it

The following application is compiled in [UseTheorem.lean](UseTheorem.lean). That file also derives the arbitrary-field and square-matrix estimates.

```lean
import Edmonds
open SymbolicRank SymbolicRank.Edmonds SymbolicRank.Uniform SymbolicRank.Indexed

example {m n p : ℕ} (u : Input m n p ℚ) (h : u.rankTwo) :
    let r := algorithms.overQ.run (dims m n p) (Tape.init u.data)
    r.val.fst.nat = commRank (pencilMatrix u.A u.B) ∧
    r.cost ≤ algorithms.overQ.factor * (2*10^29+1) * (m+n+p+1)^14 ∧
    ∀ i : Fin r.tape.data.size, ratBinarySize r.tape.data[i.val] ≤ 2*u.limit+3 := by
  obtain ⟨c, rfl, spec⟩ := edmonds_rank_two
  obtain ⟨ok, small⟩ := spec.rational m n p u h
  exact ⟨ok.2.2.1.1, Finishes.fast ok, small.cells⟩
```

### A concrete rational input

For $A(x)=\operatorname{diag}(x/2,(x-2)/3)$ the determinant is $x(x-2)/6$. The only maximizing label among $0,1,2$ is 1. Save the following in a temporary Lean file and run `lake env lean path/to/file.lean` from this directory after building.

```lean
import Edmonds
open SymbolicRank SymbolicRank.Edmonds SymbolicRank.Uniform SymbolicRank.Indexed

def pencil : Input 1 2 2 ℚ :=
  ⟨!![0, 0; 0, -2/3], fun _ => !![1/2, 0; 0, 1/3]⟩

example : pencil.rankTwo := by
  intro i
  simpa using Matrix.rank_le_card_width (pencil.B i)

#eval
  let out := algorithms.overQ.run (dims 1 2 2) (Tape.init pencil.data)
  (out.val.fst.nat, (out.val.snd.snd.snd.atIdx 0).nat, out.cost)
```

The output `(2, 1, 2048906)` gives the rank, label and actual charged instruction count. It is one measured execution. The proof of the general bound does not use this measurement.

## One execution, two ways to inspect it

The instruction set is the inductive syntax in [RCore](RCore.lean). A program can contain returns, arithmetic gates, tests, visits, sequencing, conditional branches, bounded loops with early exit, and calls to fixed subprograms. Expressions contain only the argument, literals below 128, the scalar constants zero and one, the empty buffer, word primitives, selection and composition. There is no constructor for an arbitrary host-language function or a claimed cost.

[RCostTerm](RCostTerm.lean) and [RCostExec](RCostExec.lean) evaluate this syntax. Each evaluated primitive costs one instruction in addition to its operands. For example, an indexed read pays for the base handle, the index expression and the one-cell lookup. A field gate pays for both address expressions plus ten instructions including the reads, arithmetic, append and control. A scalar test pays for its address expression plus seven. A branch charges its test and the branch actually taken. A loop charges its count and initial state, each visited body and any executed finishing code.

Each word is an index, scalar address, pair of handles or array handle. A lookup of a missing **word** returns the reference to the literal zero. This implements implicit zero vectors and polynomial tails. A read of a **scalar** at an invalid address is forbidden. An append writes a single new cell. Sets use Boolean masks, and enumerating candidates, preserving interactions and checking masks all cost loop iterations. Arithmetic on indices computes strides, offsets, fixed powers, counters and bounded tuple indices. Neither field data nor arbitrary lists are packed into an index. No primitive compares compound values. The model specifies logical reads and writes, leaving the physical buffer implementation and word widths open.

For the algebraic proofs it is convenient to project a command to [`Job`](UCore.lean), keeping the field requests and loop visits. [`Same`](RReal.lean) relates this projection to a typed computation. It matches gates with their actual addresses, both possible outcomes of each test and every visit. The type `Makes` packages a single command with this proof for every allowed environment. [`Stops`](UTermination.lean) is an inductive, finite execution. It has no rule for an illegal field read or a zero divisor. Every gate extends the scalar tape by exactly one element.

Let $g,z,v$ be the numbers of gates, zero tests and visits. Put $E=6g+4z+4v$. [`Cmd.exec_spec`](RCost.lean) proves that the charged execution and its projection agree on result, final tape, safety and peak, and that the full instruction count $T$ satisfies

$$
E\le T\le K_c(E+1),\qquad K_c=\texttt{c.factor}.
$$

An expression carries a proof that its cached upper bound equals the structural recurrence on its syntax. The interpreter computes actual time by evaluating the expression. For a loop, each executed iteration keeps a visit, paying for another execution of the body. Thus $K_c$ depends only on the fixed code. [`Same.finishes`](RProof.lean) transfers the bound and the postcondition to the same `Cmd.run` result. No cost is supplied as input to the interpreter.

## Exact upper bounds

Put $N=m+n+p+1$ and $W=N^4+np(1+\min(n,p))(m+1)^{11}$. Lean's `size m n p` is $N-1$. For the following values of $U$, [UEntry](UEntry.lean) and [Edmonds](Edmonds.lean) give $E\le U$ and $T\le K_c(U+1)$.

| Command | Witness coordinates | $U$ |
| --- | --- | --- |
| `withGrid` | First three of $32(m+2)^3$ supplied distinct elements | $10^{29}W$ |
| `overQ` | $0,1,2$, with the full grid generated internally | $10^{29}W$ |
| `anyField` | $1,u,u^2$ in $\mathbb F(u)$ | $10^{230}WN^{141}$ |

[RBounds](RBounds.lean) derives powers 14 and 155, and power 25 in $n+1$ for the fast square case with $m\le n^2$. Loading external files is separate. Copying a dense input into the prescribed layout would take $O((m+1)np)$ cell operations plus the supplied grid, if any. Writing the certificate is included in the bound.

The arbitrary-field algorithm represents an auxiliary rational function by two coefficient arrays with degree bound $d=10^{64}N^{47}$. A gate constructs raw polynomials $P,Q$ by convolution and finds a short pair $R,S$ by eliminating the linear equations of $RQ-SP=0$. Here $Q$ is nonzero and any nonzero solution has $S\ne 0$. The height proof guarantees such a solution. This is why a factor $O((d+1)^3)$ appears in the general estimate. This construction is intended for a worst-case guarantee. Its full dense arrays are far too large for practical evaluation.

## Rational intermediates

[`Input.bits`](InputFields.lean) is the maximum of [`ratBinarySize`](HeightQ.lean) over all input cells and is zero on an empty array. This counts both magnitudes and a sign, with one digit for zero. Let $D=(\ell+1)d$ with $\ell$ this maximum. The algorithm receives no height or bit-length advice.

[`SmallRationals`](RProof.lean) proves three facts about the executed path.

1. [`BitSafe`](URatTrace.lean) covers each operand, result and test value. The cross products and raw denominator have magnitude at most $2^{2D}$. The raw numerator has magnitude at most $2^{2D+1}$. [RatTrace](RatTrace.lean) identifies the two exact divisions that recover the reduced fraction.
2. Every reduced fraction on the final scalar tape has size at most $2D+3$ bits. This covers all earlier gate results because the tape only grows.
3. [UGcd](UGcd.lean) bounds the Euclidean run for reduction by $4D+1$ quotient-remainder rounds per gate, hence at most $g(4D+1)$ in total. It checks the quotients, remainders and intermediate products. The two final exact divisions are separate.

Height is proof instrumentation. The public run uses a constant zero height function. The proof transfers the size results to its scalar tape and the exact sequence of operations in its projection. The binary machine argument in the paper and implementation details of host integer libraries are outside this proof.

## Reading the subroutines

Modules beginning with `U` contain the typed programs, their mathematical specifications and bounds. The corresponding `R` modules construct the finite commands and prove the matching relation. Begin with the row of interest and follow imports toward smaller operations.

| Task | Typed program | Executable command |
| --- | --- | --- |
| Build, scan and tabulate arrays | [ULoop](ULoop.lean) | [RBuild](RBuild.lean), [RLoop](RLoop.lean) |
| Dot products and matrix operations | [UMatrix](UMatrix.lean) | [RMatrix](RMatrix.lean) |
| Gaussian elimination and pivot inverse | [UElim](UElim.lean) | [RElim](RElim.lean) |
| Factor coefficients and form the networks | [UFactor](UFactor.lean), [UFacEntry](UFacEntry.lean) | [RFactor](RFactor.lean), [RFacEntry](RFacEntry.lean) |
| Five-block tests and three-coordinate shifts | [UTinySolve](UTinySolve.lean) | [RTinyJob](RTinyJob.lean) |
| Activation of missing terminals | [UScalar](UScalar.lean), [ULayer](ULayer.lean) | [RScalar](RScalar.lean), [RLayer](RLayer.lean) |
| Rank augmentation | [URank](URank.lean) | [RRank](RRank.lean) |
| Point and minor | [UShort](UShort.lean), [UInput](UInput.lean) | [RShort](RShort.lean), [RInput](RInput.lean) |
| Coefficient arithmetic over the base field | [UAux](UAux.lean), [USim](USim.lean) | [RAux](RAux.lean), [RSim](RSim.lean) |
| Calling conventions | [UEntry](UEntry.lean), [UFields](UFields.lean), [URational](URational.lean) | [REntry](REntry.lean), [RPrograms](RPrograms.lean) |

The underlying mathematical argument includes the [local alternative](Interaction.lean), [activation](Activate.lean), [rank step](RankStep.lean), [three-value reduction](Compress.lean) and [polynomial height estimate](Peak.lean).

## Execution tests

After building, use the two invocations below. They run in separate processes because the Lean 4.28.0 interpreter could fault on shutdown after a combined run on the test machine.

```sh
lake env lean --run RTests.lean
lake env lean --run RTests.lean two
```

[RTests](RTests.lean) compares the typed program, erased command and charged interpreter. It verifies ranks and witnesses independently by small-grid enumeration and cofactor expansion, compares tapes and peak heights, and checks both cost inequalities. The test over the prime field of order 1009 uses the supplied grid. The auxiliary-field test runs all four operations and a zero test at degree bound two. It exercises the simulator without instantiating the impractical universal degree bound.

The test oracle, output comparisons and diagnostic printing are separate from the solver. The printed values of `factor` are evaluations of the structural constants. The proofs use the structural expressions directly, with no numerical estimate taken from the test output.

