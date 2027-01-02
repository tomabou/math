# Verification record

The checked statement is [SEDC.shortest_even_directed_cycle](../SEDC.lean). Its companion [SEDCAudit.vertex_lists](../checks/Audit.lean) spells out the input and output arrays, successor and closing arcs, pairwise distinctness, evenness, minimality, and the size of the dense input. The audit imports the main theorem. No proof module imports the audit.

## Sources checked

| Item | Version or SHA-256 |
|---|---|
| Lean | 4.28.0, x86_64 Linux, commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b` |
| Mathlib | `8f9d9cff6bd728b17a24e163c9402775d9e6a365` |
| Existing [weighted-edmonds](../../weighted-edmonds/) | [tomabou/math at 927464a6a824](https://github.com/tomabou/math/tree/927464a6a824f3e530491500d80ec5b12be2a3e4/weighted-edmonds) |
| Digest of the existing project's [source list](../../weighted-edmonds/SHA256SUMS) | `cf98b26bd5fb8ec811073640adf90ed7b0bdd3be4bfebfa9cb51a197caea286e` |
| Digest of the new project's [source list](../SHA256SUMS) | `1c593328601aea33ab5272ed5a52dd43557ed5b51ff6bf0f822624fb2faca691` |

The [integration base](https://github.com/tomabou/math/tree/27d2147e9d139a8ba166539b4710130b5c7032ec) has the same `weighted-edmonds` tree as the paper's earlier source revision. Its Git tree ID in both commits is `e1377ac9aeacc516af6f30c07d2b8770e064648d`.

The new digest list identifies the 37 modules in the proof, the downstream audit, the build configuration and the standard Lean checking scripts. The optional [Lean4Lean script](../checks/replay-extra.sh) was checked separately with SHA-256 `2a2a5c3bbc97dbfafcae8fefe0c310764906c23ab01b72275875a5227e27e17c`. The article and documentation are outside that list.

## Results

| Check | Observed result |
|---|---|
| `python3 recheck.py --sources-only` | Both source lists matched. All local proof modules belong to the root import closure. |
| `lake build` | Successful, including the root theorem. |
| `bash scripts/verify.sh --replay` | All 37 local modules compiled into an empty output directory with warnings treated as errors. The independent audit succeeded against this build. The Lean kernel replayed all 37 modules against their imports. |
| `LEAN_NUM_THREADS=1 lake env leanchecker -v --fresh SEDC` | The Lean kernel replayed the root and its imports in an empty environment. |
| Separate source tree | Both projects were unpacked without generated objects. Only the pinned third-party packages were restored. Lake rebuilt the required modules of both projects and the standard verification script passed. |

Lean reported

~~~text
'SEDC.shortest_even_directed_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'SEDCAudit.vertex_lists' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The audit checked that the proof depends on the existing common-center theorem, the search and scaling algorithms, matrix multiplication, inversion and determinant computations, and the simulation and event bounds. A separate traversal of the main theorem’s declaration dependencies with Lean’s `CollectAxioms` reached a declaration from each of the 37 proof modules. Lean also checked both graph examples on page 1 of the [Japanese guide](../paper/guide-ja.pdf).

See [Verification.md](Verification.md) for the Lean kernel commands.

## Supplemental check

We also checked the proof with [Lean4Lean](https://github.com/digama0/lean4lean/tree/9e068dc21e6bebb8642e00c91305d03794355c46), built with Lean and Batteries 4.28.0. This implementation derives from the Lean kernel and shares its object format. It is an additional consistency check.

With one module per process, Lean4Lean replayed **780 declarations across 37 local modules** against their imports. The per-module command uses the upstream fix for freeing compacted regions and exact module selection, as described in [Verification.md](Verification.md).

A small driver calls the upstream `replay` on the declaration `SEDCAudit.vertex_lists` starting from an empty environment. It checks that the resulting environment includes this theorem, the main theorem, `WSlope.Global.canonical_centers`, `UValueSearch.chooseSetting` and `UCost.RCost.Protocol.execute` as theorems. The run checked **37,185 declarations** and found just the three axioms above. This number counts declarations added by the checker. It concerns the selected proof and its dependencies, whereas Lean's `--fresh` command above processes the full imports.

## Manuscripts

The [English paper](../paper/main.pdf) and [Japanese paper](../paper/main-ja.pdf) were also typeset from their individual TeX files in separate empty directories. Text extracted with `pdftotext -layout` matched the corresponding project editions. The 35 label names and their assigned numbers agree between the languages. The [Japanese guide](../paper/guide-ja.pdf) is an illustrated summary.

The mathematical interpretation of the input, the adequacy of the primitive operations and the exposition in the papers remain open to independent review.
