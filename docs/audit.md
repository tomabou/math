# Reproducing the proof

[Main theorem](../WLMI.lean) · [Expanded specification](../Audit.lean) · [Proof guide](technical-note.md) · [Archived check output](../verification.txt)

## Environment

Use a trusted checkout on Linux with Bash, GNU coreutils (including `sha256sum`), Git, `find`, `awk`, Python 3.10+ and [elan](https://github.com/leanprover/elan). The Python inventory check uses only the standard library. Lean is pinned to [4.34.1](../lean-toolchain). [Lake](../lake-manifest.json) fixes mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and records the transitive package revisions. The first build needs network access for missing packages and cache files. Expect a substantial build and allow extra time for a full kernel replay.

Run the following from the repository root.

```sh
bash replay.sh --release
```

This runs all checks. A successful release replay prints `Fresh kernel replay passed.` and exits with status zero. The wrapper clears `LEAN_PATH` and defaults to two Lean threads to limit memory use. To reduce parallelism, use `LEAN_NUM_THREADS=1 bash replay.sh --release`.

## Three levels of checking

| Command | Checks |
|---|---|
| `bash replay.sh --check` | Compares files with the inventories and traces local imports from `WLMI.lean`. Requires Python only in addition to Bash and basic shell utilities. No Lean run or network access. |
| `bash replay.sh` | Adds the [original verification script](../verify.sh), Git revision and tracked dependency change checks, and Lean [edge cases](../tests/EdgeCases.lean). |
| `bash replay.sh --release` | Adds `lake env leanchecker -v --fresh WLMI`. This replays the main module and its imports in an empty kernel environment, including mathlib and OAI. |

The original script checks the current file hashes, requests the mathlib cache for the imports used by this project, runs `lake build WLMI` and then `lake env lean Audit.lean`. For a clean source build, start with a checkout containing no `.lake/` directory. The `--fresh` flag on `leanchecker` concerns the kernel environment. It can replay existing compiled Lean modules. It uses Lean's own kernel.

The [test file](../tests/EdgeCases.lean) and [audit file](../Audit.lean) import the result and are checked separately. Neither lies in the main theorem's import closure. The tests are logical consequences of the specification and theorem, including nonemptiness of each tape space, empty rows, too few columns and a negative singleton weight.

## What the audit asks Lean to prove

1. Apply `WLMI.uniform` to the two matrices and a real weight vector. Rephrase the objectives with determinants, linear independence, cardinalities and real sums. Use the cardinality theorem for the sample space to express expectation as total time divided by $2^{\text{bits}}$.
2. Show the exact cost of any generated program as a sum of setup, input, randomness, pairing, execution and output costs. Check a finite-budget observer against the time and output of the run.
3. Check bounds on primitive costs, the cost of every fair bit, and agreement of typed and erased executions.
4. Display the statement and axiom dependencies. Reject dependencies of `WLMI.uniform` outside `propext`, `Classical.choice` and `Quot.sound`. Traverse the statement and proof dependencies within the bundled WLMI and OAI modules to reject any reachable partial or unsafe definition.

Some metaprograms used in elaboration are partial. They generate proof terms that Lean checks. The [recorded output](../verification.txt) reports 20,853 reachable local declarations checked for partial or unsafe definitions. The report concerns the original build and can be compared with a new run. Verification of the formal statement leaves a separate mathematical question for reviewers, namely whether the [instruction semantics](../WLMI/Language/Instructions.lean) and [contract](../WLMI/Readout.lean) describe the intended computation.

## File inventories and provenance

The repository is based on the verified `WLMI-Lean.zip` distribution with SHA-256

```text
c516c838889c31970c2239a18a65c58888285db6204cda410d94c8aadda33b04
```

The 333 WLMI and 189 OAI modules, `Audit.lean`, the Lake configuration and `verify.sh` are unchanged. The original Japanese `README.md` is now [README.ja.md](../README.ja.md). The [Japanese guide](../GUIDE.md) and [verification record](../verification.txt) preserve the original presentation. The repository also supplies English documentation, the paper, an example suite and the replay wrapper.

[`docs/verified.sha256`](verified.sha256) is the original 532-file inventory retained byte for byte. To repeat the digest calculation shown in the archived record, use this inventory in place of the current root inventory.

```sh
LC_ALL=C grep -v '  verification[.]txt$' docs/verified.sha256 | sha256sum
# 319c089015c1f85eb79ac756074d0afa196bd9196a40d1ac36c73179cd1fd70c  -
```

The [current inventory](../SHA256SUMS) covers every original file except the superseded README. It also covers the revised Japanese README, the previous inventory, `replay.sh`, [the inventory checker](../scripts/check.py) and the Lean tests. The English documentation and the paper are outside this proof inventory. The checker verifies the previous manifest digest and compares the local source set with the modules reachable through this distribution's single-import lines. The checks detect changed files when compared with a trusted inventory. Authenticity depends on obtaining the checkout from a trusted source.

The [OAI files](../OAI/) are the local dependency closure used for tensor exponent results. They come from [this snapshot of the weighted linear matroid intersection project](https://github.com/tomabou/weighted-linear-matroid-intersection/tree/8cd450e01a02f2328b3f5060ef1c69c02cdb700a/OAI). See [OAI-ORIGIN](../LICENSES/OAI-ORIGIN) and [the applicable Apache 2.0 license](../LICENSES/OAI-Apache-2.0.txt). The proof builds these modules from source.

## Development

After an intentional source edit, the release hashes should fail. To work on a changed tree with the pinned dependencies, use the ordinary Lake commands.

```sh
lake build WLMI
lake env lean Audit.lean
lake env lean tests/EdgeCases.lean
```

Keep the archived inventory for comparing a future revision with the published result.
