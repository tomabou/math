# Verification record

**Fast Witness Recovery for Weighted Linear Delta-Matroid Intersection** · 26 December 2026

[Theorem and contract](Delta/Main.lean#L27) · [Proof map](docs/proof-map.md) · [Manuscript](paper/main.pdf) · [Standalone proof replay](verification/proof-replay.md)

The main check builds the project, audits the axioms used by 19 declarations, checks separate regression lemmas and replays every local library module. A second check exports the transitive dependencies of the selected theorems and runs six checkers on the same file. The examples at the end test small instances independently.

## Scope of the claim

The theorem is about **one finite randomized arithmetic and comparison program for all inputs** at fixed ground type, field and parameters. Its result and cost are projections of the same [`Machine.run`](Delta/Machine.lean#L47). Program nodes contain no arbitrary operation count. The model charges operations on individual field, weight and bit cells. A branch can use a fixed choice of addresses after the required observations. The bound concerns path length, with integer weight magnitudes contributing to the size. It does not bound the description or generation of the program, bit complexity, space, or wall-clock time of the Lean or Python software.

The abstract square-multiplication assumption in [Theorem 1](Delta/Main.lean#L50) is explicit. The ordinary and Strassen corollaries give closed alternatives. No design choice in the Python code is a premise of those proofs. The relationship between the mathematical problem and the formal statement, credit to earlier work and the prose proof require scholarly review.

## Rebuild and replay

The reference runs used Linux x86-64, Git, Bash, Python 3 and the following releases. With [Elan](https://leanprover-community.github.io/get_started.html), the local toolchain file selects the Lean version.

| Component | Version or revision |
|---|---|
| [Lean](lean-toolchain) | 4.37.1 · `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib](lakefile.toml) | v4.37.1 · `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Dependency lock](lake-manifest.json) | Nine exact Git revisions, including mathlib |

From the project directory, with Python 3.10 or later, run

```sh
python3 scripts/check-source.py
bash scripts/verify.sh
```

The first command works without Lean or network access. The [manifest](PROOF-SHA256SUMS) covers 87 files in `Delta/`, the root library `Delta.lean`, `Audit.lean`, `Regression.lean`, `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. Its SHA-256 digest, also printed in §11, is

```text
018ac108ef0e1eb86680da100941389fb74af2667ceaf81a3d1070a0be084bf0
```

The manifest identifies the proof inputs. It excludes the manuscript, helper scripts, test data, downloaded dependencies and generated files. To compare an intentionally modified proof, build a separate working copy with the Lake commands below. The snapshot check is designed to reject changed proof inputs.

[`scripts/verify.sh`](scripts/verify.sh) checks the manifest before and after verification. It clears user Lean paths and requests mathlib's binary cache for 25 direct imports and their dependencies. `--no-cache` skips that request. It does not remove existing artifacts or disable fetching missing Git dependencies. Use the following commands to inspect the individual Lean steps.

```sh
lake --wfail build Delta
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Regression.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose Delta
```

The serial module replay limits peak memory. [`verification/modules.txt`](verification/modules.txt) lists the 88 local modules replayed. The [regressions](Regression.lean) exercise the empty input, zero and nonzero divisors with different path costs, twists, a forced negative optimum, characteristic two, failure on a feasible input, and projected witnesses. No library theorem imports those tests.

[`Audit.lean`](Audit.lean) fails on any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`. [All 19 reported axiom lists](verification/axioms.txt) contain precisely those three. In particular, the audited statements have no dependency on `sorryAx`. The module replay uses compiled imports. The export check below includes the imported declarations used by the audited targets.

A second run used fresh checkouts of the nine pinned dependencies and an initially empty mathlib cache. It fetched 2,537 cache files and rebuilt the project. Its module list, axiom lists, exported proof digest and theorem index agreed with the first run.

## Check the proof terms separately

```sh
python3 scripts/export.py --check all
diff -u verification/targets.txt build/export/targets.txt
diff -u verification/declarations.csv build/export/declarations.csv
diff -u verification/replay.txt build/export/replay.txt
```

[`export.py`](scripts/export.py) reads the targets from the audit, runs `leanexport`, checks that each name occurs exactly once as a theorem and rejects unsafe or unapproved axioms. The [target list](verification/targets.txt) includes the main theorem, its specializations, the projected theorem, the triangle identity and the intermediate algorithmic statements. The [index](verification/declarations.csv) records the one-based line number and expression identifiers of the type and proof of each target. These numbers refer only to this exact export.

| File or check | Reference result |
|---|---|
| `build/export/verified.ndjson` | 261,561,016 bytes · 4,902,241 lines |
| `leanchecker`, `leanchecker-paranoid` | Both accepted |
| `nanoda_bin`, `con-leche`, `con-ron`, `lean4lean` | All four returned status zero |
| [Replay record](verification/replay.txt) | 19 targets · three permitted axioms |

The SHA-256 digest of the export is

```text
fdee776133738889c7ec360f4a6d4df8baa2e8904415f0bd3ddaad6e041eefd7
```

The default invocation without `--check all` runs only `leanchecker`. With `--check none` the script exports and inspects the declarations without a replay. Checkers are taken from the selected Lean distribution. Additional binaries may be platform-dependent. Each invocation writes its log below `build/export/`. The six invocations share the Lean export and some infrastructure, so they should not be treated as six independent proofs of the result.

After a matching full replay, `python3 scripts/package-proof.py` produces `dist/delta-lean-kernel.zip` with the export, index, upstream licenses and [standalone instructions](verification/proof-replay.md). The Git source tree omits this large generated file. No export or code belongs in the paper's TeX archive.

## Reproduce the finite experiments

Use Python with assertions enabled. The examples need only the standard library.

```sh
python3 examples/triangle.py
python3 examples/projected.py
python3 reference check --full
```

| Experiment | Range checked | Recorded output |
|---|---|---|
| [Triangle](examples/triangle.py) | Over $\mathbb F_7$, 343 labelings, 27 states each, and 343 recursive answers | [294 optimal, 42 suboptimal, 7 zero roots](verification/triangle-results.txt) |
| [Projection](examples/projected.py) | All pairs of two-by-two skew presentations with twists, one public and one private index per side | [1,024 pairs over $\mathbb F_2$ and 144 over $\mathbb F_3$](verification/projected-results.txt) |
| [Determinant tests](reference/solver/handoff_check.py) | Order two over fields of size 2, 3 and 5, order three over fields of size 2 and 3. Only the order-two binary run includes diagonal loops. | [Polynomial tables and local quadratics](verification/reference.txt) |
| [Signed weights](reference/solver/check_weighted.py) | All order-two inputs with weights in $\{-1,0,1\}$ over the fields of size 2 and 3. Also six regressions and 72 seeded instances. | [9,216 binary and 1,296 ternary weighted instances](verification/reference.txt) |

For the optional [offline view](examples/triangle.html), install Playwright for Python and Chromium, then run `python3 scripts/check-view.py`. The [test](scripts/check-view.py) exercises all 343 control selections. It squares the four-term expression restricted to each partial state and compares all coefficients against separate six-by-six Laplace expansions. It also checks the displayed decisions, output vertices and profits, and tests both languages at widths from 320 to 1,440 pixels. The reference run used Playwright 1.62.0 and Chromium 156.0.8078.79. All 9,261 comparisons passed. The browser example and its test are optional and do not enter the proof build.

The numerical examples illuminate the algebra and the failure cases. They do not establish the general theorem. For the reproducible typesetting check, see [paper/README.md](paper/README.md).
