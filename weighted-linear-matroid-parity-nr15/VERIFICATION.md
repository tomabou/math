# Checking the weighted parity theorem

[Overview](README.md) · [日本語の検証記録](VERIFICATION15.ja.md) · [Elementary theorem](Elementary15.lean) · [Rank theorem](NR15.lean)

## Replay

Use the directory that contains [lean-toolchain](lean-toolchain). The project pins Lean 4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. Use a Linux shell with elan, Git, Python 3 and GNU coreutils. For a new checkout, allow network access to retrieve the pinned dependencies. Build artifacts in `.lake/` are excluded from the release.

```sh
export LEAN_NUM_THREADS=2
sha256sum --check --quiet SHA256SUMS15
bash scripts/replay15.sh --cache --kernel
```

[replay15.sh](scripts/replay15.sh) runs the checksum checks itself when the manifests are present. It builds `NR15`, `Elementary15`, `NR53.OperationAudit` and `NR53.ReadReserve`. It then checks the theorem statements, audits the declarations, exercises the formal examples and compares the compiled integer-operation references against the table in [docs](docs/IntegerUses15.tsv). With `--kernel` it finishes with `lake env leanchecker --fresh -v Elementary15`. The `--cache` option requests the Mathlib cache. The [Japanese record](VERIFICATION15.ja.md) lists individual commands.

For a longer dependency trace, the following optional commands retain the paths. An index for local reading is [already included](proof-index15.html). Regenerating it can change the bytes depending on the Python and compression library versions. Check the manifests before doing so.

```sh
NR15_INTEGERS=1 NR15_PATHS=1 lake env lean -DautoImplicit=false ProofTrace15.lean > final15.trace
python3 scripts/check-integers15.py final15.trace
python3 scripts/index15.py final15.trace
```

## Recorded results

The [original build record](checks15/lake.txt) reports a source rebuild of the 8,135 `NR15` modules in the import closure, with existing artifacts for the supporting libraries. The first build took 35,256 seconds on that system. The [build output](checks15/build-output.txt) contains linter warnings. The final incremental invocation completed with no `NR15` module rebuilt. The [original kernel replay](checks15/kernel.txt) exited successfully.

For the manuscript distribution the proof files were unpacked and checked again. A second run of `bash scripts/replay15.sh --kernel` used the existing build artifacts, checked the audits and completed the fresh kernel replay successfully. Here `--fresh` starts kernel replay with an empty environment. It does not ask Lake to recompile every module. The replay uses Lean's own kernel. As usual, its environment replay omits unsafe and partial declarations.

Both [main axiom reports](checks15/results.txt) list exactly `propext`, `Classical.choice` and `Quot.sound`. The two main statements apply to one program and fixed constants for all dimensions, pairings, integer weights and valid weight bounds.

| Check | Recorded result and scope |
|---|---|
| [AllAxioms15](AllAxioms15.lean) | [12,581 bundled modules and 253,253 declarations](checks15/declarations.txt) imported by `Elementary15`, including generated and private declarations. No new axioms, `sorry` terms or dependencies outside the three listed axioms were found. The check excludes unimported compatibility modules. |
| [ProofTrace15](ProofTrace15.lean) | [136,896 reachable declarations and 136 checkpoints](checks15/trace.txt) from the rank theorem in the bundled `NR15`, `NR53`, `UMP` and `OAI` libraries. No reachable unsafe or partial declaration, and no dependence on `NR53.weighted_linear_matroid_parity`. |
| [Integer operations](scripts/check-integers15.py) | 1,041 distinct direct references matched, 79 in `Code` and 962 in `Fixed`. The checker compares the first three columns of the [inventory](docs/IntegerUses15.tsv). The final two columns are explanatory annotations. |
| [Ghost15](Ghost15.lean) | [Inspection of two families of auxiliary integers](checks15/ghost.txt) in proof declarations and type annotations. The [cost guide](docs/Cost15.ja.md) describes its scope. |
| [Worked15](Worked15.lean) | Deductions about output masks on two explicit inputs using the theorem and its audited run. |

The checks concern the formal statements and their dependencies. They provide no machine-word bound and do not check the natural-language manuscripts. The [elementary derivations](Elementary15) account separately for primitive instructions, delayed reads and execution.

## Identifying a release

The [proof-input manifest](checks15/proof-inputs.sha256) covers 12,793 files including all 12,786 Lean sources, pinned package configuration, three scripts and the integer-reference inventory. Its SHA-256 is

```text
5957d057d24dfa648df1ef58b83b4f8026066931c1fb6a67bb33cfba2a43725a
```

[SHA256SUMS15](SHA256SUMS15) covers every distributed file except itself. It also covers the papers, their sources, citation metadata and documentation, which may change without affecting the proof-input digest. The [attributes](.gitattributes) retain the original bytes of `lakefile.toml`, which contains mixed line endings.
