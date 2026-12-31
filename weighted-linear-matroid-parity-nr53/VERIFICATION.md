# Verification record

[Main theorem](NR53/Main.lean#L32) · [Proof guide](docs/ProofGuide.md) · [日本語](README.ja.md)

## Identify the proof without building

On Linux or WSL, first run `cd weighted-linear-matroid-parity-nr53` from the root of tomabou/math. Run the following commands in this project directory.

```sh
sha256sum checks/proof-inputs.sha256
sha256sum --check --quiet checks/proof-inputs.sha256
sha256sum --check --quiet SHA256SUMS
```

The expected SHA-256 of [checks/proof-inputs.sha256](checks/proof-inputs.sha256) is

```text
64764951792ec9db2bf9ac512ce61cf8cd2c46571219431fab3904fea94731b5
```

This manifest lists 4,641 inputs in the order used for the original archive. It includes 4,633 library modules, four top-level Lean diagnostic files, the toolchain, both Lake files and [docs/IntegerUses.tsv](docs/IntegerUses.tsv), which the trace checker reads. [SHA256SUMS](SHA256SUMS) additionally covers the documentation, notices, scripts, proof index, recorded results and the bilingual paper. Each check is silent on success. Content digests identify files and do not establish mathematical correctness on their own.

## Reproduce the Lean checks

The recorded environment used Linux x86-64 under WSL, [Lean 4.34.1](lean-toolchain) and [mathlib revision d13f23b7](lakefile.toml). [lake-manifest.json](lake-manifest.json) fixes nine external packages. Preserve these revisions when reproducing this result.

With Elan, Git, Bash and GNU coreutils available, `bash scripts/replay.sh` runs the sequence below after checking the proof-input manifest. It requires network access for missing dependencies and caches. The full build and kernel replays may take considerable time. The two kernel commands are separate so a reviewer can replay just the imports of the main theorem or also the modules imported by [NR53.lean](NR53.lean).

```sh
lake exe cache get
lake build NR53
lake env lean Audit.lean
lake env lean AllAxioms.lean
lake env lean ProofTrace.lean
lake env lean Examples.lean
lake env leanchecker --fresh -v NR53.Main
lake env leanchecker --fresh -v NR53
```

## What the recorded checks establish

| Check | Scope | Recorded output |
| --- | --- | --- |
| Lake | The library target completed successfully with 8,010 jobs. | [Build excerpt](checks/build.txt) |
| [Audit.lean](Audit.lean) | The full theorem type, execution definitions and selected axiom dependencies. | [Theorem audit](checks/axioms.txt) |
| [AllAxioms.lean](AllAxioms.lean) | Transitive axiom dependencies for 113,676 declarations, including generated and private declarations in the three libraries. The only dependencies on axioms were `propext`, `Classical.choice` and `Quot.sound`. | [Library audit](checks/all-axioms.txt) |
| [ProofTrace.lean](ProofTrace.lean) | Starting at the main theorem, the checker reached 62,601 NR53, 8,131 UMP and 1,018 OAI declarations along references within the three libraries. It found 27 selected checkpoints and matched 531 integer-operation references. | [Trace](checks/trace.txt) |
| [Examples.lean](Examples.lean) | Type checks the application in characteristic two and runs 21 `#guard` checks, including the separate small-instance solver. | [Example output](checks/examples.txt) |
| Fresh kernel replay | Lean replayed the dependencies of `NR53.Main` and separately those of the aggregate `NR53` module. Both checks exited successfully. | [Main theorem](checks/kernel.txt) and [full library, Japanese](checks/original-recheck.ja.txt) |

The trace counts declaration references, including types and proof terms. Its distances are shortest path lengths in that graph. They do not count run-time operations. The main theorem imports neither [NR53.RefCode](NR53/RefCode.lean) nor [NR53.Worked](NR53/Worked.lean). To list predecessor pointers after a build, run `NR53_PATHS=1 lake env lean ProofTrace.lean`.

## Origin of these records

The [original recheck log](checks/original-recheck.ja.txt) records a clean build of all three bundled libraries in a fresh extraction of `NR53-Lean.zip`. Only the nine external dependencies reused earlier build products. All 4,633 pairs of `.olean` and `.ilean` files matched the preceding build byte for byte. The four diagnostic outputs also matched.

The archive used in that recheck had SHA-256 `3905ef63b78c6240b90a7194e019f5a8a0685d8171785a78d7818733a94b6d5e`. The log refers to that archive and its original offline index. Its two historical file hashes do not identify a GitHub download.

Packaging preserved every proof input and the original diagnostic results byte for byte. It added English documentation, updated the UMP source notice and Japanese overview, adjusted the offline index to use project-relative links and generated new file manifests. The Lean checks above were completed before packaging. The packaging step verified byte identity without running a further Lean build.
