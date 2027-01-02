# Reproducing the Lean checks

The entry point is [SEDC.lean](../SEDC.lean). All commands below run from `shortest-even-directed-cycle/` with Lean 4.28.0, Lake, Git, Bash and Python 3.9 or later. A first build needs the packages in [lake-manifest.json](../lake-manifest.json). Keep the manifest in place. The [verification record](Validation.md) identifies the sources checked for this version.

## Source layout

The sibling directory `../weighted-edmonds/` is the existing [weighted Edmonds development](https://github.com/tomabou/math/tree/927464a6a824f3e530491500d80ec5b12be2a3e4/weighted-edmonds). This project uses it as a relative path dependency. A checkout of the repository, or the source bundle with both directories, provides the required layout.

- The pinned repository revision for the shared source is `927464a6a824f3e530491500d80ec5b12be2a3e4`.
- The Mathlib revision is `8f9d9cff6bd728b17a24e163c9402775d9e6a365` (v4.28.0).
- [recheck.py](../recheck.py) checks the digest of the shared project's own `SHA256SUMS` and the files named by that list. It checks this project's [SHA256SUMS](../SHA256SUMS) and verifies that all modules in `SEDC/` belong to the root import closure. The independent audit imports the theorem and is deliberately outside that closure.

## Routine verification

~~~sh
python3 recheck.py --sources-only
lake build
bash scripts/verify.sh
~~~

The standard [script](../scripts/verify.sh) runs the source checks, builds `SEDC`, and runs Lean on the root and [checks/Audit.lean](../checks/Audit.lean) with warnings treated as errors. The expected axiom reports are

~~~text
'SEDC.shortest_even_directed_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'SEDCAudit.vertex_lists' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The audit inspects the shapes of the 28 opcodes and the six program constructors. It checks the dependency closure of the trace interpreter, event result and input encoder against the graph specification and the accounting definitions. It also checks actual proof dependencies on the common-center theorem, matrix multiplication and elimination, chart selection, the binary protocol, the field simulation and edge recovery. The final statement in terms of vertex lists is proved directly from the public theorem.

Independent checks cover graphs of order zero or one, opposite arcs, a triangle, and both diagrams on the first page of the [Japanese guide](../paper/guide-ja.pdf). The theorem `touching_absent` proves that the two triangles sharing a vertex have no even simple cycle. The theorem `chorded_answer` forces the returned matrix in the second diagram to consist of the four perimeter arcs.

## Isolated compilation and replay

~~~sh
bash scripts/verify.sh --replay
~~~

After the standard checks, the script excludes existing builds of `SEDC` from the Lean search path. It compiles every local module into a temporary directory in import order, treating warnings as errors. It checks the root's axiom set, runs the independent audit against the temporary build and invokes `leanchecker -v SEDC`. The checker replays the declarations of each local module against its imports.

For a separate kernel replay of the root **including imported declarations**, use

~~~sh
bash scripts/verify.sh --fresh
~~~

After a Lake build the isolated check can also be run on its own, with one Lean worker and both replay modes, using

~~~sh
lake env python3 recheck.py -j 1 --replay --fresh
~~~

The two replay modes use the Lean kernel. They do not constitute a separate implementation of its type theory. The digest lists cover the sources and checking configuration. The article and the descriptions of the computational model require independent reading.

## Optional replay with Lean4Lean

A separate [script](../checks/replay-extra.sh) runs an additional type checker. It takes a full Git checkout of [Lean4Lean](https://github.com/digama0/lean4lean) and a build of this project. On Linux, with Git, Bash, tar, Python and the Lean toolchain available, run

~~~sh
git clone https://github.com/digama0/lean4lean.git ../lean4lean
bash checks/replay-extra.sh ../lean4lean
~~~

The script archives an exact revision into a temporary directory. It selects the versions of Lean and Batteries used by this project. It builds two commands, one that checks individual modules against their imports and one that replays the proof of `SEDCAudit.vertex_lists` in an empty environment. The audit theorem includes the main theorem in its dependencies. The driver checks that both theorems and three library theorems were installed and that the resulting environment has exactly the three expected axioms.

The upstream command for individual modules uses an [upstream correction to memory release](https://github.com/digama0/lean4lean/commit/9fc9c838a9656bf420bfc9f94a8f64330502bc95) and selects one exact module name per process. The declaration checker and the code of the two mathematical projects are unchanged. This additional test is outside the Lean proof and the standard verification process.

## Typesetting

~~~sh
bash scripts/build-paper.sh
~~~

The [English TeX source](../paper/main.tex) includes the common layout, metadata and bibliography. The script runs pdfLaTeX three times without shell escape and checks the log for unresolved references, missing characters and overfull boxes.

The [Japanese paper](../paper/main-ja.tex) has the same section, theorem and equation numbering. Use `bash scripts/build-paper-ja.sh` with CJKutf8 and the Wadalab Japanese fonts installed, including `wadalab.map`.

The [Japanese guide](../paper/guide-ja.tex) is a separate XeLaTeX document. To rebuild it, install Noto Serif CJK JP and Noto Sans CJK JP and run `bash scripts/build-guide.sh`.
