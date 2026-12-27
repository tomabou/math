# Verifying the formalization

The statement to inspect is [`BoundedRank.fixed_coefficient_rank`](../Main.lean#L59-L76). [`Examples.lean`](../Examples.lean) imports it and gives independent checks of the statement and model. Run the commands below from the Lean project directory `edmonds-coefficient-rank` inside `tomabou/math`.

## Environment

| Component | Pinned version |
| --- | --- |
| Lean | [`leanprover/lean4:v4.28.0`](../lean-toolchain), release commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b` |
| mathlib | [v4.28.0](https://github.com/leanprover-community/mathlib4/tree/8f9d9cff6bd728b17a24e163c9402775d9e6a365), commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365` |
| Dependency graph | [Lake manifest](../lake-manifest.json) with all nine Git revisions |
| Local check | Linux x86-64, elan 4.5.0, Bash |

Use [elan](https://github.com/leanprover/elan) to install the toolchain selected by the project. Git and network access are needed to fetch missing dependencies. Keep the manifest in place when reproducing this version. `lake update` is unnecessary.

## One command

```sh
bash scripts/verify.sh --cache --fresh
```

[`verify.sh`](../scripts/verify.sh) accepts either flag independently. With `--cache` it requests precompiled artifacts for the mathlib modules directly imported here and their dependencies. If the service is unavailable, Lake can still build the dependencies from source. Omit `--cache` to skip that request. Building mathlib from source takes considerably longer.

The script clears inherited `LEAN_PATH` and `LEAN_SRC_PATH` before invoking Lake. It defaults to two Lean threads for building. Kernel replay uses one thread to limit peak memory. `--fresh` affects kernel replay only. To force a new build of the project itself, start with a newly extracted source tree containing no `.lake/build`.

## What each check covers

1. **Build.** `lake build` checks all 94 project modules. [The Lake configuration](../lakefile.toml) treats warnings as errors. The main file also prints its axiom dependencies.
2. **Axiom audit.** `lake env lean -DwarningAsError=true scripts/Audit.lean` imports `Examples` and checks that its transitive imports include every root-level `.lean` file. It traverses the axiom dependencies of every declaration in those modules. [The audit](../scripts/Audit.lean) rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. This also rules out `sorryAx`.
3. **Local kernel replay.** The script passes every root module name to `lake env leanchecker --verbose`. For each module Lean loads the imports and replays the module's logical declarations in the kernel.
4. **Replay from an empty environment.** With `--fresh` the script also runs `LEAN_NUM_THREADS=1 lake env leanchecker --fresh --verbose Main`. This replays `Main` and its entire import closure, including the mathlib material used in the proof. The examples are downstream of `Main` and covered separately by the preceding check.

Lean's [replay code](https://github.com/leanprover/lean4/blob/v4.28.0/src/lean/LeanChecker/Replay.lean) skips unsafe and partial declarations. The audit counts these separately. It checks that each such project entry is a compiler-generated `._unsafe_rec` helper outside the dependency traversal of the main theorem. No project source introduces an unsafe or partial implementation.

## Local results for this version

The local build, audit, replay of the 94 modules and empty-environment replay of `Main` all exited successfully. The Lean build reported 1,887 jobs including dependencies. The relevant audit output was

```text
'BoundedRank.fixed_coefficient_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
Excluded by leanchecker, compiler recursion helpers unused by the main proof: 53
Checked 4154 declarations in 94 modules. Axioms [propext, Quot.sound, Classical.choice]
```

The [GitHub Actions workflow](../../.github/workflows/verify-edmonds-coefficient-rank.yml) runs the build, audit and local kernel replay on manual dispatch and on pushes or pull requests that touch this project or its workflow. The results above were obtained locally. A hosted run requires a repository with Actions enabled.

## Inspecting the mathematical claim

The audit checks the formal terms. To review the specification, start with [formal rank](../BDMinors.lean#L69), [the program language](../ModelMachine.lean#L151), [the costed interpreter](../ModelMachine.lean#L196), [preparation of loop bounds](../AlgorithmPlan.lean#L30), [input and intermediate bit lengths](../AlgorithmRational.lean#L137) and [the binary execution](../BinaryRank.lean#L76). The [computation guide](Computation.md) documents the links between these definitions.

The quantifier order fixes the constants depending on the coefficient rank bound before the input. The formal development uses classical mathematics to obtain these finite data. Its polynomial bounds count the specified high-level instructions, including the preparation on input dimensions. They do not measure Lean compilation, proof checking or the initial search for the fixed data as the rank bound varies.

## Rebuilding the paper

The [English source](../paper/main.tex) includes its diagram and bibliography. A standard TeX Live installation with pdfLaTeX, TikZ and the packages listed in the preamble suffices. In a writable copy run

```sh
cd paper
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
done
```

The preview was produced from the same source on A4 paper. Its 22 pages contain no unresolved references. The [Japanese exposition](Proof-ja.md) is independently readable in GitHub Markdown.
