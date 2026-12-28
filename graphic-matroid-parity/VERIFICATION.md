# Verifying the Lean development

The entry point is [`GMP.lean`](GMP.lean). It imports the entire local library.
The result to check is [`GMP.main : GMP.MainStatement`](GMP.lean#L70).
The [statement](GMP/Solver/Main.lean#L19) requires a unique scalar trace and
mask, absence of a cycle, optimality and the explicit real inequality.
The [independent statement check](scripts/Statement.lean) writes out the
encoding of the two labelled edges of each pair and uses the equivalent
degree-one test for a multigraph forest.

## Quick start

From the root of `tomabou/math` or the unpacked GitHub archive, run
`cd graphic-matroid-parity`. This [project directory](https://github.com/tomabou/math/tree/main/graphic-matroid-parity)
contains `replay.sh`. All commands and checksum paths below are relative
to it.

Use a fresh checkout with Python 3.11 or later, Bash, Git, curl 7.81 or
later, tar, Zstandard and [elan](https://github.com/leanprover/elan).
If you have an independently trusted copy of §16 of the paper, compare
the output of `sha256sum sources.sha256` with the printed digest and run
`sha256sum --check --quiet sources.sha256` before running any scripts.
Review the optional `.github/fetch_pins.py` separately. The inventory
covers proof inputs and excludes the GitHub infrastructure.

To build and check the project, run

```sh
bash replay.sh --check-files
elan toolchain install "$(cat lean-toolchain)"
python3 -B .github/fetch_pins.py
LEAN_NUM_THREADS=2 bash replay.sh
```

The optional Python line prepares shallow Git checkouts at the exact
commits in the lockfile. Omit that line to let Lake clone dependencies
normally. The launcher checks the source inventory and the Git revisions,
obtains the mathlib cache for imported modules, and runs all the checks
below. See [Reproducing the verification](docs/Reproduce.md) for resource
measurements, cache behavior and GitHub runner selection.

Provision space for the Lean installation, dependency checkouts, caches
and generated files. A working budget for a fresh build is at least
25 GiB of free disk and 16 GiB of RAM. More memory may be useful for
the full replay. Reduce `LEAN_NUM_THREADS` to
one if needed. A clean build of this many modules can take several hours.

The following commands select other modes.

| Command | Scope |
| --- | --- |
| `bash replay.sh --check-files` | Compare tracked proof inputs and the dependency lockfile with the release inventory. No Lean invocation. |
| `bash replay.sh --no-cache` | Build and verify without requesting a mathlib cache download. Existing build products may still be used. |
| `bash replay.sh --fresh` | Replace the project-only kernel replay by a replay from an empty environment, including the imported Lean, mathlib and UMP declarations. |
| `bash replay.sh --fresh --no-cache` | Use the full kernel replay while skipping the explicit mathlib cache download. |

The `--fresh` flag selects the kernel's starting environment.
To elaborate the project sources again, use a new checkout without
a `.lake` directory and run the following command. It disables Lake's
shared artifact cache and retains the explicit mathlib cache download.
Add `--fresh` for the full kernel replay.

```sh
LAKE_ARTIFACT_CACHE=false LEAN_NUM_THREADS=2 bash replay.sh
```

## Checks

1. The launcher compares the complete inventory of Lean sources under `GMP/`
   and `Tests/`, the Lean, Python and shell sources under `examples/` and
   `scripts/`, the root file, launcher, toolchain and package files with
   `sources.sha256`. It checks direct dependency pins and compares
   every Git checkout in the Lake lockfile with its recorded commit.
   A build first checks that the active Lake binary and the compiler selected
   by `lake env` report the pinned Lean 4.34.1 revision. A local elan
   override or a custom `PATH` can take precedence over `lean-toolchain`.
2. `lake build GMP` builds the root and its imports. [Audit.lean](scripts/Audit.lean)
   inspects the declarations of every imported local module, including private
   and generated declarations. It rejects locally declared axioms and axiom
   dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The
   launcher compares the actual imported module names with the complete file
   inventory. When several modules prove a theorem of the same name,
   the audit also inspects direct references in each additional body.
3. [Statement.lean](scripts/Statement.lean) checks that the imported project
   theorem has the exact type `GMP.MainStatement` without parameters.
   For a single finite procedure on every raw input, it identifies the
   checked result and cost with the fixed-record evaluation, proves equality
   of both masks, verifies the [implementation rules](GMP/Execution/Physical.lean#L51)
   for all raw inputs, and matches each record event to a consecutive block of
   scalar events. This correspondence gives both length bounds. The check
   also displays the axiom dependencies of the scalar evaluator, the
   realization theorem, the ordered expansion, [the elimination of index literals](docs/Constants.md) and the guarded solver using just 0 and 1 as index literals. The
   [checked library](docs/Safe.md) and [its use throughout the program](GMP/Bounded/Program.lean)
   are covered by `GMP.safe_access`. The input case `n = 0`
   has a constant allowance. There can be no edge pair with endpoints in
   `Fin 0`, so this case has `m = 0`.
4. [tests.py](scripts/tests.py) elaborates every module under `Tests/` in a
   separate Lean process with warnings treated as errors. When a test imports
   another test, the script checks the prerequisite first and puts its object
   file in a fresh temporary directory for this run. The launcher also
   checks the [dependency explorer](scripts/Explore.lean) and the [reference interface](examples/Reference.lean).
   It runs the [worked examples](examples/Paper.lean) and the [first branch](examples/Screen.lean)
   with the same warning policy. The [first-branch comparison](examples/compare_screen.py)
   checks all 907 default graphs, including the success flag, the exact
   counts and the ordered list of scalar events. It also runs the [four tests](examples/Certified.lean)
   and [checks their outcomes and ordered traces](examples/compare_certified.py),
   including every stopping point and the branch that requests a continuation.
   The [simplification observer](examples/Simplified.lean) applies these tests to
   the surviving labels. Its [comparison](examples/compare_simplified.py) checks the
   ordered events through restoration or transfer on 930 graphs in the two modes. See the [cutoff comparison](docs/Adaptive.md).
   [A seven-vertex example](examples/crossed.py) checks all 64 selections and
   the 16 local cofactor supports. The [two-extension calculation](docs/TwoUpdates.md)
   checks the residual pivots and the resulting forests on a fixed example.
   [The connected example](docs/Restart.md) checks the remaining records,
   the fresh search and two alternative choices on the same input.
   The [dense comparison](docs/Examples.md) and larger suites
   are available separately.
5. [Replay.lean](scripts/Replay.lean) loads the local object files in the
   actual import closure of `GMP`. It initializes a kernel with the external
   dependencies alone and asks Lean's `Kernel.Environment.replay` to check
   the local declarations together. The replay map has one entry per name.
   The script submits any additional local theorem bodies with that name
   under a fresh name in a temporary extension of the checked environment.
   This includes local theorems already present in the external environment. The `--fresh` alternative
   invokes Lean's bundled `leanchecker` on the entire import closure from
   an empty environment. Both use the Lean kernel and the same
   [filter for unsafe and partial declarations](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/Replay.lean#L177-L184).
   In this build all 260 excluded local names carry the `partial` flag and
   end in `_unsafe_rec`. For instance, the kernel checks the definition of
   [`GMP.Execution.Code.eval`](GMP/Execution/Code.lean#L54). Its companion
   `GMP.Execution.Code.eval._unsafe_rec` is available to the
   [code generator](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/Compiler/LCNF/ToDecl.lean#L100-L107).
   Proofs produced by tactics remain subject to kernel checking. The replay
   checks do not certify the compiler or the native code used in the examples.

   The [exclusion check](scripts/Exclusions.lean) walks types, stored bodies,
   mutual definitions and recursor rules across the imported environment.
   It follows each repeated local body as well as the retained declaration.
   It fails if the main theorem, its evaluation rules or any of the other
   listed roots reach an excluded declaration. To see every excluded name,
   append `--list` to the command for that check.

Individual checks after a successful `lake build GMP` can be run as follows.

```sh
lake env lean -DwarningAsError=true scripts/Statement.lean
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env python3 -B scripts/tests.py
lake env lean -DwarningAsError=true --run scripts/Exclusions.lean
lake env lean -DwarningAsError=true --run examples/Paper.lean
lake env lean -DwarningAsError=true --run examples/Screen.lean
lake env python3 -B examples/compare_screen.py
lake env lean -DwarningAsError=true --run examples/Certified.lean
lake env python3 -B examples/compare_certified.py
lake env lean -DwarningAsError=true --run examples/Simplified.lean
lake env python3 -B examples/compare_simplified.py --compare
python3 -B examples/crossed.py
python3 -B examples/two_updates.py
python3 -B examples/restart.py
lake env lean -DwarningAsError=true --run scripts/Replay.lean
lake env leanchecker -v --fresh GMP
```

The direct audit command prints one row per imported local module. The
launcher additionally compares those rows with the source tree.

## Supplementary checks

The [verification record](docs/Verification.md) covers the two kernel
checks of the library. The [supplement](docs/Supplement.md) gives commands
for two further checks. The first compiles all 172 supplementary test
modules and replays their declarations over the imported library. It
traces the dependencies of the 14 test declarations indexed by name in
the paper. The second rebuilds the imported part of the linear matroid
parity project at the pinned revision and compares the resulting objects.

## Inspecting a dependency path

After building the library, run

```sh
lake env lean --run scripts/Explore.lean
lake env lean --run scripts/Explore.lean GMP.Capped.price_bound GMP.Execution.Code.scalar_spec
```

The script reads the local object files and follows references in the types
and bodies of declarations from `GMP.main`. It prints a shortest path to
each requested name together with the source module. The default targets
include the cycle equivalence, scalar cost comparison, physical sparse
operations, representability, first branch, ordered search, time summation and the dense solver used in examples. The latter has no
path from the fast result. The search includes private and generated
declarations and stops at external modules. When a name occurs more than
once, this local search uses the last body encountered during file traversal.
Use `scripts/Reach.lean` to inspect the binding selected by Lean.
This is a navigation aid.
The kernel replay and axiom audit are separate checks.

For a table with six entry points, including transitive references to UMP,
see [the referee index](docs/Referee.md#trace-the-stored-proof-terms).
The standard replay checks the source of `scripts/Reach.lean`.
To generate the full table separately, run

```sh
lake env lean --run scripts/Reach.lean > reach.tsv
```

## Dependencies

The package pins Lean 4.34.1 and these direct Git dependencies.

| Dependency | Commit |
| --- | --- |
| [mathlib](https://github.com/leanprover-community/mathlib4) | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| [Unweighted linear matroid parity](https://github.com/tomabou/linear_matroid_parity_nr32) | `e239aabf281d5200566e0c545d35a6824c868acb` |

Transitive revisions are in [lake-manifest.json](lake-manifest.json).
The audit relies on Lean, the pinned dependencies and the scripts in this
checkout. As with any executable verification tool, inspect the source of a
checkout obtained from an untrusted party before running it. The inventory
detects changes relative to the included manifest. Authenticating the
release itself requires a trusted copy or a trusted commit.

## Maintaining a release

After reviewing source changes, `python3 -B scripts/roots.py --missing` lists
imports needed by the root file. `python3 -B scripts/roots.py --check` checks
the source import graph. These helpers expect one import per line. The
subsequent Lean audit uses the actual module table.

After the review, `bash replay.sh --record` updates `sources.sha256` and exits
without running any proof check. Include the resulting file and run the
verification again before release.

The [GitHub workflow](https://github.com/tomabou/math/blob/main/.github/workflows/graphic-matroid-parity.yml)
at the root of `tomabou/math` checks the inventory on pushes and pull
requests that affect the project or its workflow. Start the full proof job manually with
**Run workflow** on a trusted release ref. Choose **project** or **fresh**
and supply the label of a Linux x86-64 runner with sufficient RAM, disk
and execution time. The workflow verifies and extracts the pinned Linux
toolchain in the runner's temporary directory. The workflow and bootstrap
helper are outside the proof inventory.
