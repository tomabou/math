# How to reproduce the proof check

The project uses Lean 4.28.0 with automatic implicit declarations disabled. The verified source set is version 26.

The original [version 26 manifest](checks/v26-SHA256SUMS) records 9,125 files at their original paths. The project [SHA256SUMS](SHA256SUMS) contains the same entries except for Markdown guides. All Lean files, build settings, dependency pins, notices and the verification script retain their original bytes and paths. The guides now live under [docs](docs/) with updated relative links. This packaging step does not repeat the kernel check. The recorded run below covers version 26.

For an offline check of the proof inputs, run `bash scripts/check.sh --sources`. The SHA-256 of this proof-input manifest is `85eac1d80d69ef808bd9b69d08629d2015d76a11a6a4c0369338769909c0c3a9`.

## Run the checks

From the project directory, with Git, Bash and Elan installed, run

~~~sh
bash verify.sh --cache --fresh
~~~

The script checks the original file hashes, resolves the pinned dependencies and requests the relevant mathlib cache. With dependencies already present the command is `bash verify.sh --fresh`. Omitting `--fresh` skips the final replay. The project builds many small modules and needs several gigabytes of free space. A cold build can take many hours. `LEAN_NUM_THREADS=1` may help on memory-constrained systems.

- [WeightedLDMI](https://github.com/tomabou/WeightedLDMI/tree/4bf4af0f4c5ce31640b2c1701b77401517dd2573) is pinned at `4bf4af0f4c5ce31640b2c1701b77401517dd2573`. Its proof manifest is checked separately.
- [mathlib](https://github.com/leanprover-community/mathlib4/tree/8f9d9cff6bd728b17a24e163c9402775d9e6a365) is pinned at `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
- The local [OAI sources](OAI/LinearAlgebra) include the integral tensor-rank bound used by the matrix algorithms. Their provenance is given in [LICENSES](LICENSES/OAI-ORIGIN).

## Recorded run

The [complete log](checks/verify26.log) records an execution of `bash verify.sh --fresh` with dependencies already available. Lake completed 11,532 jobs. Its warnings are retained. The recorded wall time includes the work performed by that run with existing build artifacts.

| Check | Recorded result |
| --- | --- |
| [Theorem](FastLDMI/Main.lean) and [supplementary library](FastLDMI/ProofChecks.lean) | Built |
| [Audit](Audit.lean) and [axiom scan](Checks.lean) | 9,176 modules in FastLDMI, LDMI and OAI, with 166,995 declarations including 95,770 theorems |
| Transitive axioms in the scan and the main theorem | `propext`, `Classical.choice`, `Quot.sound` |
| [Cost](CostAudit.lean), [operands](OperandAudit.lean), [pairing](PairAudit.lean), [guards](GuardAudit.lean) | Passed |
| `lake env leanchecker --fresh --verbose FastLDMI.ProofChecks` | Passed, including imported declarations |
| Script exit code | 0 |

The last four source checks inspect particular expressions and dependencies in this implementation. They support a review of the cost model and are separate from the proof terms. The mathematical manuscript is outside the scope of kernel checking.

The SHA-256 of the original manifest is `618e2ab49c12cc5ec0dba56f23b7567dc00b2f37aadb0e9a64006cda79ecf801`. The SHA-256 of the run log is `498e8f6dd6026eb270f168c10777b624c96f98d86682ba303c76b8fa714b4fb4`. Run `sha256sum -c --quiet PACKAGE-SHA256SUMS` from this directory to check the whole distribution, including the paper and the log.
