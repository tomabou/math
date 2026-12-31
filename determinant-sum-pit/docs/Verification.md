# Checking the proof

The theorem is [`BoundedRank.fixed_sum_pit`](../DetSumPIT.lean). The Lake package depends on the sibling [bounded coefficient rank project](../../edmonds-coefficient-rank/), tested against [repository commit cb51856](https://github.com/tomabou/math/tree/cb518560cf3931b19baabdc307563e84492b56a8/edmonds-coefficient-rank). Keep the sibling directories together. The [toolchain](../lean-toolchain) selects Lean 4.28.0. The [manifest](../lake-manifest.json) pins mathlib [v4.28.0](https://github.com/leanprover-community/mathlib4/tree/8f9d9cff6bd728b17a24e163c9402775d9e6a365) and its Git dependencies.

## Source snapshot

The [checksum list](lean-sources.sha256) identifies the exact source files for the proof. It covers the 16 modules here, the two Lean checks, the shell script and Lake configuration, and the sibling's root Lean sources and Lake configuration. The list itself has SHA-256 `1be94351207a1d6adc5bce6fd9a8bfc32504bbcb1ca49e195823b1bf901126ea`. A compatible update to either project may change the list.

To compare a checkout with this snapshot on a system with GNU coreutils, run this optional check from `determinant-sum-pit` using LF line endings.

~~~sh
sha256sum -c docs/lean-sources.sha256
~~~

## Commands

Run from `determinant-sum-pit` in the repository.

~~~sh
bash scripts/verify.sh --cache --fresh
~~~

The flags are independent. `--cache` requests the mathlib modules used by both projects. If the cache is unavailable, Lake can compile them from source. `--fresh` adds a replay of the entire import closure in an empty kernel. To repeat just the build, theorem inspection, axiom audit and examples, run

~~~sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true scripts/Examples.lean
~~~

The [script](../scripts/verify.sh) clears inherited Lean search paths. Its kernel checks use one thread to limit memory. The build treats warnings as errors. The normal `leanchecker` pass takes every root module name explicitly. A separate fresh replay starts with `DetSumPIT`.

## Audit scope

[Audit.lean](../scripts/Audit.lean) prints the complete theorem statement and its axioms. It finds every root-level Lean file and requires its module to be imported by the audit. It traverses the dependencies of each local declaration, accepting only `propext`, `Classical.choice` and `Quot.sound`. The check rejects `sorryAx`. Lean's [kernel replay](https://github.com/leanprover/lean4/blob/v4.28.0/src/lean/LeanChecker/Replay.lean) omits unsafe and partial declarations. The audit checks that any such entries in this package are compiler-generated recursion helpers unused by the main proof.

[Examples.lean](../scripts/Examples.lean) specializes the theorem to the polynomial $X^2-X$ over the field of two elements. The two determinants have different orders. Every field point evaluates to zero and the certified decision bit is $0$. Other examples check an empty sum, cancellation of identical terms with opposite weights, and zero-order determinants with unbounded rational input precision.

## Local checks

Lean 4.28.0 on Linux checked the theorem and the 16 root modules. The original build used [1fd2242](https://github.com/tomabou/math/tree/1fd224219e25f833b7bc4e0aacff200ed86f1734/edmonds-coefficient-rank) and passed the additional full replay. The sibling Lean sources, manifests and project configurations are identical at the two cited revisions. Rebuilding the 16 local modules in a separate tree with the second revision gave the same theorem and axiom set. The verification script reported

~~~text
'BoundedRank.fixed_sum_pit' depends on axioms: [propext, Classical.choice, Quot.sound]
Excluded by leanchecker, compiler recursion helpers unused by the main proof: 0
Checked 422 declarations in 16 modules. Axioms [propext, Quot.sound, Classical.choice]
~~~

## Inspecting the specification

1. [Input and polynomial](../PITShape.lean) define the rank restriction on active variable coefficients and the weighted sum in the multivariate polynomial ring. [Full arrays](../PITLine.lean) are the common-order special case.
2. [Primitive programs and interpreter](../../edmonds-coefficient-rank/ModelMachine.lean) define the execution record. [Certificates](../../edmonds-coefficient-rank/ModelBackend.lean) connect the mathematical function and the work budget to the same code. [Static work](../../edmonds-coefficient-rank/ModelWork.lean) bounds every execution.
3. [Dimension expressions](../../edmonds-coefficient-rank/ModelPoly.lean) and [startup](../PITPlan.lean) cover computation of the exact loop counts, grid length and buffer capacity from $m,n$.
4. [Rational measurement](../PITRational.lean) proves that changing the allowed height does not change the program. [BitBound](../../edmonds-coefficient-rank/AlgorithmRational.lean) accounts for rational operands, results and intermediate integers. [Counters](../../edmonds-coefficient-rank/AlgorithmCounters.lean) handle control data.
5. [The final statement](../DetSumPIT.lean) quantifies the programs and both polynomials before the input dimensions and data. The arithmetic time bound counts the specified elementary operations. The bit bound concerns intermediate values in direct rational arithmetic. No processor, memory layout, or register width is assumed.
