# Verifying the formalization

The statement to inspect is [`BoundedRank.fixed_coefficient_rank`](../Main.lean#L59-L77). [`Examples.lean`](../Examples.lean) tests the statement and model. [`ReadingExamples.lean`](../ReadingExamples.lean) checks 22 results used to illustrate the paper. Both modules import `Main`. Run the commands below from the Lean project directory `edmonds-coefficient-rank` inside `tomabou/math`.

## Environment

| Component | Pinned version |
| --- | --- |
| Lean | [`leanprover/lean4:v4.28.0`](../lean-toolchain), release commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b` |
| mathlib | [v4.28.0](https://github.com/leanprover-community/mathlib4/tree/8f9d9cff6bd728b17a24e163c9402775d9e6a365), commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365` |
| Dependency graph | [Lake manifest](../lake-manifest.json) with all nine Git revisions |
| Local check | Linux x86-64, Lean 4.28.0 release toolchain, Bash |

Use [elan](https://github.com/leanprover/elan) to install the toolchain selected by the project. Git and network access are needed to fetch missing dependencies. Keep the manifest in place when reproducing this version. `lake update` is unnecessary.

## One command

```sh
bash scripts/verify.sh --cache --fresh
```

[`verify.sh`](../scripts/verify.sh) accepts either flag independently. With `--cache` it requests precompiled artifacts for the mathlib modules directly imported here and their dependencies. If the service is unavailable, Lake can still build the dependencies from source. Omit `--cache` to skip that request. Building mathlib from source takes considerably longer.

The script clears inherited `LEAN_PATH` and `LEAN_SRC_PATH` before invoking Lake. It defaults to two Lean threads for building. Kernel replay uses one thread to limit peak memory. `--fresh` affects kernel replay only. To force a new build of the project itself, start with a newly extracted source tree containing no `.lake/build`.

## What each check covers

1. **Build.** `lake build` checks all 95 project modules. [The Lake configuration](../lakefile.toml) treats warnings as errors. The main file also prints its axiom dependencies.
2. **Axiom audit.** `lake env lean -DwarningAsError=true scripts/Audit.lean` imports `Examples` and `ReadingExamples` and checks that their transitive imports include every root-level `.lean` file. It traverses the axiom dependencies of every declaration in those modules. [The audit](../scripts/Audit.lean) rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. This also rules out `sorryAx`.
3. **Declaration names.** [CheckNames.lean](../scripts/CheckNames.lean) checks 120 names from the paper and the proof guides. To see their full types, run `lake env lean scripts/CheckNames.lean`. The type listings aid a manual comparison with the text.
4. **Local kernel replay.** The script passes every root module name to `lake env leanchecker --verbose`. For each module Lean loads the imports and replays the module's logical declarations in the kernel.
5. **Replay from an empty environment.** With `--fresh` the script also runs `LEAN_NUM_THREADS=1 lake env leanchecker --fresh --verbose Main`. This replays `Main` and its entire import closure, including the mathlib material used in the proof. Both example modules depend on `Main` and are checked in the preceding step.

Lean's [replay code](https://github.com/leanprover/lean4/blob/v4.28.0/src/lean/LeanChecker/Replay.lean) skips unsafe and partial declarations. The audit counts these separately. It checks that each such project entry is a compiler-generated `._unsafe_rec` helper outside the dependency traversal of the main theorem. No project source introduces an unsafe or partial implementation.

## Local results for this version

The local build, audit, declaration checks, replay of all 95 modules and empty-environment replay of `Main` succeeded. The build reported 1,888 jobs including dependencies. The relevant audit output was

```text
'BoundedRank.fixed_coefficient_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
Excluded by leanchecker, compiler recursion helpers unused by the main proof: 53
Checked 4208 declarations in 95 modules. Axioms [propext, Quot.sound, Classical.choice]
Checked 120 declaration names from the paper and guides.
```

The project retains the 94 source modules of the [initial formalization](https://github.com/tomabou/math/tree/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank). The extra module accounts for 54 declarations, including 22 named theorems. The Lean checks concern the code. Section 10 and the [correspondence table](Lean-map-ja.md) explain how it relates to the written proofs. The final span argument in Section 11 is outside the formalization.

## Inspecting the mathematical claim

The audit checks the formal terms. To review the specification, start with [formal rank](../BDMinors.lean#L69), [the program language](../ModelMachine.lean#L151), [the costed interpreter](../ModelMachine.lean#L196), [preparation of loop bounds](../AlgorithmPlan.lean#L30), [input and intermediate bit lengths](../AlgorithmRational.lean#L137) and [the binary execution](../BinaryRank.lean#L76). The [computation guide](Computation.md) documents the links between these definitions.

The quantifier order fixes the constants depending on the coefficient rank bound before the input. The formal development uses classical mathematics to obtain these finite data. Its polynomial bounds count the specified high-level instructions, including the preparation on input dimensions. They do not measure Lean compilation, proof checking or the initial search for the fixed data as the rank bound varies.

## Building the papers and the Hexagon archive

Each [English](../paper/main.tex) or [Japanese](../paper/main-ja.tex) source includes the diagrams and bibliography. Use a current TeX Live installation with pdfLaTeX, Latin Modern, TikZ and the packages in the preamble. The Japanese translation additionally needs LuaLaTeX, LuaTeX-ja and the Harano Aji fonts. No Lean installation is required for either paper.

From the project directory, choose one of the following commands. The [build script](../scripts/build-paper.py) uses the Python 3 standard library. It compiles each source three times in its own temporary directory with shell escape disabled and checks the log for warnings.

```sh
# English paper and single-source archive
python3 scripts/build-paper.py

# Both papers and the same English archive
python3 scripts/build-paper.py --japanese
```

Outputs go to `build/paper/`. The tracked copies in `paper/` are unchanged. The archive `hexagon.zip` contains exactly the English `main.tex` at its root. The Japanese source is for LuaLaTeX and is distributed separately in this repository.

The [English PDF](../paper/main.pdf) has 32 pages in this revision. The [Japanese PDF](../paper/main-ja.pdf) accompanying [version 2](https://hexagonmath.org/2612.09187v2) has 33 pages. Changes to TeX packages or fonts can affect page breaks. If the layout changes, update the [page index](Lean-map-ja.md) as well. The separate [Japanese Markdown exposition](Proof-ja.md) follows its own section numbering.
