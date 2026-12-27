# Reproducing the proof

[Joint theorem](../WLMI.lean) · [Expanded specification](../Audit.lean) · [Proof guide](technical-note.md) · [Version 2 check output](verification-v2.txt) · [Version 1 check output](../verification.txt)

The main target for version 2 is **[`WLMI.uniform_rational`](../WLMI.lean)**. It fixes one compiler before the dimensions, field, input and random tape. The arithmetic bounds apply to matrices over any field and arbitrary real weights. When both matrices and the weights are rational, the same program also has a polynomial bound on binary lengths on every tape. The [scope statement](../paper/audit.tex) describes how the proofs fit together.

## Environment

Use a trusted checkout on Linux with Bash, GNU coreutils (including `sha256sum`), Git, `find`, `awk`, Python 3.10+ and [elan](https://github.com/leanprover/elan). The Python inventory check uses only the standard library. Lean is pinned to [4.34.1](../lean-toolchain). [Lake](../lake-manifest.json) fixes mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and records the transitive package revisions. The first build needs network access for missing packages and cache files. Expect a substantial build and allow extra time for a full kernel replay.

Run the following from the repository root.

```sh
bash replay.sh --release
```

The release command runs the checks at all three levels below. Look for `Fresh kernel replay passed.` and a zero exit status. A final inventory check follows that message. The wrapper clears `LEAN_PATH` and defaults to two Lean threads to limit memory use. To reduce parallelism, use `LEAN_NUM_THREADS=1 bash replay.sh --release`.

## Three levels of checking

| Command | Checks |
|---|---|
| `bash replay.sh --check` | Compares files with the inventories and traces local imports from `WLMI.lean`. Requires Python only in addition to Bash and basic shell utilities. No Lean run or network access. |
| `bash replay.sh` | Adds the [build and audit script](../verify.sh), Git revision and tracked dependency change checks, and Lean [edge cases](../tests/EdgeCases.lean) and [rational trace checks](../tests/RationalCases.lean). |
| `bash replay.sh --release` | Adds `lake env leanchecker -v --fresh WLMI`. This replays the main module and its imports in an empty kernel environment, including mathlib and OAI. |

The [build script](../verify.sh) checks the current file hashes, requests the mathlib cache for the imports used by this project, runs `lake build WLMI` and then `lake env lean Audit.lean`. For a clean source build, start with a checkout containing no `.lake/` directory. The `--fresh` flag on `leanchecker` concerns the kernel environment. It can replay existing compiled Lean modules. It uses Lean's own kernel.

The [edge cases](../tests/EdgeCases.lean), [rational checks](../tests/RationalCases.lean) and [audit](../Audit.lean) import the result and are checked separately. They lie outside the main theorem’s import closure. The edge cases include nonempty tape spaces, empty rows, too few columns and a negative singleton weight. The rational checks cover the coefficient maps, the zero-size encoding, exact alarm boundaries and a repeated-squaring example showing why an operation count alone cannot bound bit lengths.

## What the audit asks Lean to prove

The two expanded statements in [Audit.lean](../Audit.lean) let a reader inspect the guarantees without relying on their short names.

1. **Objectives and arithmetic time.** The first example applies `WLMI.uniform`, the arithmetic projection of the joint theorem. It expands the three objectives into determinant tests, linear independence, cardinalities and weight sums. It uses the cardinality of the tape space to write the expectation as the sum of the run times divided by $2^{\text{bits}}$.
2. **One compiler and explicit digit bounds.** The example applying `WLMI.uniform_rational` keeps both clauses under the same existential quantifier. The bound is $Ms^e$ for fixed $M,e$ and [input length](../WLMI/History/Inputs.lean) $s$. It spells out the setup peaks, random source and generated instruction parameters. For every completed primitive it bounds the digits of the numbers in the argument and in the result, including numbers inside arrays and other composite values. It does the same for the returned value. Every real value in this rational run must have a rational representation. The bound counts the sign and digits of the reduced numerator and the digits of the positive denominator.

Other examples check the cost decomposition for any compiler, a finite-budget observer, the cost of a fair bit, the bounds on primitive costs and agreement of typed and erased execution. The [trace observer](../WLMI/History/Journal.lean) keeps completed instructions from interrupted trials. The [boundary cases](../tests/RationalCases.lean) make this visible for a two-tick inverse, including a timeout inside another timeout.

### Tracing the binary guarantee

* [`History.BinaryRun`](../WLMI/History/BinaryRun.lean) is the predicate in the joint theorem. [`at_event` and `returned`](../WLMI/History/Numerals.lean) yield the digit formulas in the audit. The additional theorem `BinaryRun.widest` bounds the sum of the setup peak lengths and the widest scalar encoding in each body record. It preserves sharing of composite values.
* [`Setup.prepared_sourced`](../WLMI/ThreadBits/PreparedSource.lean) identifies the generated program and its catalog of rectangular products. [`Indexing.supply`](../WLMI/NumberHeight/Supply.lean) covers those products. [`Digits.uniform`](../WLMI/ColorHeight/AllTerms.lean) includes the three digit routines and [the selection of products](../WLMI/ThreadBits/EpochMenu.lean).
* [`Sourced.closed`](../WLMI/NumberHeight/Whole.lean) combines these bounds. [`ClosedBound.candidates` and `ClosedChecks.polynomial`](../WLMI/ThreadBits/RuntimeCandidates.lean) cover all three time-limited candidates and propagate their bounds through the full execution. No assumption on candidate success or operand sizes remains in `WLMI.uniform_rational`.

### Checking the two source indexes

After the build, the following optional checks let readers verify the source references.

```sh
lake env lean scripts/CheckPaper.lean
python3 scripts/operand_sites.py --check
```

The first checks each row of the [paper index](paper-map.md) against the TeX line and the declaration position in the compiled Lean environment. It accepts abbreviated names in the paper. The second compares the [operand index](operand-sites.md) with the Lean query for multiplication and inversion sites. It counts direct references, including references in proofs. The execution bounds come from the theorems above.

### Axioms and scope

The audit displays the types of `WLMI.uniform_rational`, `WLMI.uniform_trace` and `WLMI.uniform`. It checks the axiom dependencies of every declaration in `auditRoots`, rejecting any axiom outside `propext`, `Classical.choice` and `Quot.sound`. It also traverses the statements and proof terms reachable from those roots within the bundled WLMI and OAI modules, rejecting partial or unsafe declarations. Some elaboration metaprograms are partial. Lean checks the proof terms they generate.

The formal result concerns the [instruction semantics](../WLMI/Language/Instructions.lean), [answer contract](../WLMI/Readout.lean) and binary lengths of the recorded values. The [multitape Turing machine simulation](../paper/binary.tex) at the end of Section 11 is a mathematical argument in the paper. Reviewing that simulation and the adequacy of the model remains separate from the Lean replay.

## File inventories and provenance

[verification.txt](../verification.txt) and [verified.sha256](verified.sha256) are historical records for version 1. To check version 2, use the current inventory and commands above. The original `WLMI-Lean.zip` distribution has SHA-256

```text
c516c838889c31970c2239a18a65c58888285db6204cda410d94c8aadda33b04
```

[The version 1 Git revision](https://github.com/tomabou/WMI_strong_nr32/tree/941c3d9a5d0b90364b9a092656bd551d301d1d2e) records the earlier paper and the proof based on that distribution. Version 2 revises the sampler, the handling of invalid matrix updates and the generator invariant. It adds the proof of binary length bounds and updates the joint statement, audit and guides. The Lean version, all nine pinned dependency revisions, all OAI sources, the original verification report and `verify.sh` are retained. See [the checker](../scripts/check.py) for the complete list of revisions to previously hashed files.

[`docs/verified.sha256`](verified.sha256) is the original 532-file inventory retained byte for byte. To repeat the digest calculation shown in the archived record, use this inventory in place of the current root inventory.

```sh
LC_ALL=C grep -v '  verification[.]txt$' docs/verified.sha256 | sha256sum
# 319c089015c1f85eb79ac756074d0afa196bd9196a40d1ac36c73179cd1fd70c  -
```

The [current inventory](../SHA256SUMS) covers the original paths except the superseded README. It also covers the added Lean sources, the revised Japanese README, the previous inventory, the replay script, the inventory checker and both Lean test files. The English documentation and the paper are outside this proof inventory.

The checker compares the old manifest with its recorded SHA-256, requires the set of changed historical hashes to be precisely `REVISED`, and admits the additional files identified by `ADDED` and `NEW_DIRECTORIES`. It checks every current digest and traces the local import closure of `WLMI.lean`. Missing, unlisted, symlinked or unreachable local sources fail the check. The inventories detect changes relative to a trusted checkout. They are not digital signatures.

The [OAI files](../OAI/) are the local dependency closure used for tensor exponent results. They come from [this snapshot of the weighted linear matroid intersection project](https://github.com/tomabou/weighted-linear-matroid-intersection/tree/8cd450e01a02f2328b3f5060ef1c69c02cdb700a/OAI). See [OAI-ORIGIN](../LICENSES/OAI-ORIGIN) and [the applicable Apache 2.0 license](../LICENSES/OAI-Apache-2.0.txt). The proof builds these modules from source.

## Development

After an intentional source edit, the release hashes should fail. To work on a changed tree with the pinned dependencies, use the ordinary Lake commands.

```sh
lake build WLMI
lake env lean Audit.lean
lake env lean tests/EdgeCases.lean
lake env lean tests/RationalCases.lean
```

Keep the archived inventory unchanged when comparing later revisions with version 1.
