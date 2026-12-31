# Verifying the two Lean developments

[日本語](VERIFICATION.ja.md) · [Paper and theorem map](LEAN-MAP.md) · [Paper sources](../paper/README.md)

Start in `weighted-linear-matroid-parity/`. The arithmetic project is here. The word project is in `word-ram/`. Both use Lean **4.34.1** with warnings as errors, Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and nine pinned packages in total. Use separate Lake build trees. Some modules have the same name in both projects.

## 1. Inspect the source files

On Linux or WSL with Bash and GNU coreutils, run

```sh
bash scripts/check.sh both --sources
```

This command works offline. It runs `sha256sum --quiet -c sources.sha256` in each project. The manifests cover the Lean files, Lake and toolchain files, replay scripts, module lists, upstream notices and recorded checks. The arithmetic manifest was regenerated for this distribution and includes its new dependency lock file. The word manifest is unchanged. The manifests detect changes relative to the listed files. They do not authenticate an author.

## 2. Build and replay

Use a fresh checkout if the goal is a source rebuild. Install Git and [elan](https://github.com/leanprover/elan) and allow the first run to fetch the pinned toolchain and packages. There are thousands of modules. Allow several gigabytes of free storage and substantial build time. The following optional commands fetch the Mathlib caches in both projects.

```sh
lean --version
lake exe cache get
(cd word-ram && lake exe cache get)
```

To build the projects and check their main modules, run

```sh
bash scripts/check.sh both
```

Choose `arithmetic` or `word` in place of `both` to check one project. On a memory-limited machine try `LEAN_NUM_THREADS=1 bash scripts/check.sh both`. Each project runs these commands with its own entry point.

```sh
lake --rehash build
lake env lean -R Lean -j1 -DwarningAsError=true Lean/PortEpochWeightedParityMain.lean
lake env leanchecker -v PortEpochWeightedParityMain
```

For the word project the module is `WordCPUMain`. Lake's `--rehash` recomputes hashes. Valid build products can still be reused. Checking the source and replaying compiled declarations are separate operations.

## 3. Replay in an empty kernel environment

```sh
bash scripts/check.sh both --fresh
```

This also runs `lake env leanchecker -v --fresh MODULE` for each main module. It loads declarations from the compiled environment and replays them into an empty Lean kernel environment. It can use considerable memory. The original scripts remain available. At the arithmetic project root, `bash replay.sh` checks each module listed in [modules.txt](../modules.txt) individually. In `word-ram/` the command `bash replay.sh --all` does this for the word project. Checking all modules separately can take considerably longer.

## Checks for this distribution

| Project | Local Lean files | Main module | Source build | Main replay | Fresh replay |
|---|---:|---|---|---|---|
| Arithmetic | 3,895 | [PortEpochWeightedParityMain](../Lean/PortEpochWeightedParityMain.lean) | Passed | Passed | Passed |
| Word | 4,210 | [WordCPUMain](../word-ram/Lean/WordCPUMain.lean) | Passed | Passed | Passed |

Both source trees were built with pinned external dependencies. Each module listed in the respective `modules.txt` had its compiled object. For both final declarations, `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`. The checks included the regular and fresh entry-point replays. They did not run thousands of separate `leanchecker` processes.

The original [arithmetic record](../VERIFICATION.txt) and [word record](../word-ram/final-checks.txt) describe earlier checks. The word project also has [release-specific notes](../word-ram/docs/VERIFICATION.md). The proof checks concern the Lean declarations in the [map](LEAN-MAP.md). The paper and [Python tests](../reference/README.md) can be read and run independently.
