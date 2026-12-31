# Reading the formal proof / 形式証明の読み方

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Main theorem](Rank2/Compiled.lean) · [Verification](VERIFY.md) · [Dependency paths](checks/Routes.md) · [日本語での詳細](DETAILS.ja.md)

The paper is self-contained with respect to the Lean development. This guide identifies the main formal results and the modules that implement the corresponding parts of the algorithm. It is a reading order. The scripts and the paper have different implementations of some subroutines.

## Start with the specification

1. [`Rank2.compiled`](Rank2/Compiled.lean) chooses a finite image and a constant. Follow [`Device.Image.complete`](Rank2/Device/Main/Proof.lean) to see both estimates for each of the two modes. The explicit corollary fixes the precision index to 999.
2. [`UniformResult.Statement`](Rank2/UniformResult/Statement.lean) binds one result record for each computation. Its work is bounded by a shape-dependent natural number. The two input conventions are handled explicitly, as are the rational height bounds. For dense input the coefficient rank bound is a promise.
3. [`Pencil.Solution`](Rank2/Complete/Support.lean) gives the exact meaning of the returned mask. See [`Pencil.rank`](Rank2/Pencil.lean), [minor witnesses](Rank2/Certificate.lean) and [the mask order](Rank2/Priority/Order.lean). For a field of two elements see [the counterexample](Rank2/Internal/TwoExample.lean).
4. [`Complete.Program.run` and `Checked`](Rank2/Complete/Kernel.lean) describe execution and the costed components. Read [`Run` and `Code.run`](Rank2/Machine.lean) for the underlying operations. [`Online.Same` and `chain`](Rank2/Online/Program.lean) track data, charged work and the height monitor through the simulation.
5. [Binary lengths](Rank2/Complete/Binary.lean) are expressed using [`Complete.Lengths`](Rank2/Complete/Lengths.lean). A [separate result](Rank2/Device/Indices/All.lean) covers specified header, address and label families. It does not claim a bound for all integer operations in arbitrary Lean code.

## Why a fixed image suffices

[`Device.Source` and `build`](Rank2/Device/Main/Build.lean) construct the program from fixed data. [`Device.Image`](Rank2/Device/File/Load.lean) encodes a precision and a finite list of natural numbers together with a proof of validity. The main theorem includes the round trip of this encoding. The list does not depend on the dimensions, the field or the input entries. [The two searches](Rank2/Device/Main/Search.lean), [their work bounds](Rank2/Device/Main/Price.lean) and [the overall proof](Rank2/Device/Main/Proof.lean) finish the construction.

Many intermediate theorems take lower-level procedures and bounds as arguments. In the uniform result the required data are supplied before the input is seen. The theorem does not bound how long it takes to find those fixed constants *as a function of the slack*.

## From matrix operations to the three searches

The links below identify mathematical topics and include some dimension-specific implementations. For the actual dependencies of the uniform theorem, see the [linked paths in the kernel declarations](checks/Routes.md). In particular, [`Device.searches`](Rank2/Device/Main/Search.lean#L32) composes the bounds for [the batch stage](Rank2/Device/Batch/Compiler.lean#L60), [the shared local stage](Rank2/Device/Local/Compiler.lean#L45) and [the final forest stage](Rank2/Device/Phase/Done.lean#L88).

| Paper | Topic | Lean entry points |
|---|---|---|
| 3 | Rectangular multiplication, elimination and grid arithmetic | [Integral tensor](Rank2/Integral.lean), [uniform multiplication](Rank2/UniformMM/Verified.lean), [elimination](Rank2/UniformElim/Verified.lean), [extensions](Rank2/UniformExtension/EndToEnd.lean) |
| 3–4 | Merging tests, compression and a change of center | [Merge](Rank2/OnlineMerge/Many.lean), [compression](Rank2/UniformPre/Verified.lean), [pivot update](Rank2/MovePivot.lean) |
| 5 | Connected scalar transfers | [Decision and witness bounds](Rank2/Internal/SpinSpeed.lean), [specialization](Rank2/Internal/Ratios.lean), [graph charges](Rank2/Internal/AuditCharged.lean) |
| 6 | Forest search, repeated restrictions and thresholds | [Transfers](Rank2/Forest/Complete.lean), [assembled search](Rank2/Forest/FromPrime.lean), [online loop](Rank2/OnlineLoop/Final.lean), [phase](Rank2/Device/Phase/Board.lean) |
| 7 | Shared local searches | [One improvement](Rank2/Begin/Compute.lean), [time and height](Rank2/LocalSpeed/Speed.lean), [the pass bound](Rank2/Retain/Pass.lean) |
| 8 | Large-gap batches | [Stage](Rank2/Large/Stage.lean), [coloring](Rank2/Large/Pass.lean), [rank argument](Rank2/Large/ReachRank.lean), [online execution](Rank2/OnlineBatch/Speed.lean) |
| 9.1–9.6 | Transition between scales, sequential recovery and the first width reduction | [Three local scales](Rank2/PivotLocal/Stage.lean), [deletion](Rank2/Assembly/Delete.lean), [assembly](Rank2/Assembly/Launch.lean), [width reduction](Rank2/Resize/Fast.lean), [height](Rank2/Assembly/Peak.lean) |

## Additional results for dimension-specific programs

* [`Rank2.main`](Rank2/Result.lean) and [`Rank2.edmonds`](Rank2/Forest/Verified.lean) concern programs selected by shape before the field and data are given. The cost being measured there is execution of the resulting program.
* [`Rank2.Triple.automatic`](Rank2/Forest/GridCanonical.lean) returns labels and a witnessing minor. [`Rank2.Triple.complete`](Rank2/Forest/GridComplete.lean) also supplies a deletion-minimal support and the exponents and signed coefficient of an actual term. [The reciprocal border](Rank2/Prime/ExponentBorder.lean) and [the coefficient identity](Rank2/Prime/ExponentIdentity.lean) explain this step.
* [Linear matroid parity](Rank2/Prime/ParityLinear.lean) is a separate special case. Section 10 of the paper develops further applications, including projected linear delta-matroids, beyond the scope of these formal results.

## Finding a declaration

For a quick check without rebuilding, [the dependency index excerpt](checks/Routes.md) links to source lines. It also includes a command to print the chain from the main theorem to a chosen declaration.

After the build, `lake env lean Refs.lean > refs.tsv` lists declarations reachable from `Rank2.compiled` in the two local libraries. Columns give the depth, declaration name, file, line if available and one predecessor in a breadth-first search. In particular, this list is a navigation aid. It omits declarations used only in supplementary theorems, and gives one route per declaration. [Audit.lean](Audit.lean) prints the types, definitions and axiom information directly from Lean.
