# A Strongly Polynomial Las Vegas Algorithm for Weighted Linear Matroid Intersection over Arbitrary Fields

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon 2612.05444](https://hexagonmath.org/2612.05444) · [PDF](main.pdf) · [TeX](main.tex) · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [CFF](../CITATION.cff)

## What the theorem guarantees

| Question | Result |
|---|---|
| Input representation | Two $r\times n$ matrices on common column labels |
| Field and weights | Any common field with exact zero tests. Signed real weights |
| Output | A heaviest common basis of size $r$ or infeasibility, a heaviest maximum-size common independent set, and a heaviest unrestricted one |
| Randomness and guarantee | Las Vegas. All answers are exact on every tape. Ties may be resolved differently |
| Cost model | Unit-cost arithmetic, comparisons and indexing |
| Worst-case work | $O(nr^3)$ for $n,r>0$ |
| Expected work | $O(nr^{3/2}\log^{O(1)}(2r))$ for $n,r>0$ |
| Bit lengths and space | Polynomial intermediate bit lengths for rational matrices and weights on every tape, including rejected trials (Theorem 1.2) |

## How it relates to other results

The [word RAM result](https://hexagonmath.org/2612.04348v2) gives a deterministic instruction bound for full-row-rank matrices over a fixed finite field with polynomially bounded integer weights. Here one program works over every field, allows real weights and has an expected arithmetic bound. For bipartite graphs given by endpoints, [2612.05948v2](https://hexagonmath.org/2612.05948v2) and [2612.06996v1](https://hexagonmath.org/2612.06996v1) exploit the additional structure.

[Compare the papers](../../hexagon/README.md) · [日本語で読む](../../hexagon/README.ja.md)

## From the paper to Lean

| Paper | Lean declaration | Toolchain |
|---|---|---|
| [Theorems 1.1 and 1.2](main.pdf#page=2) | [`WLMI.uniform_rational`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-matroid-intersection-nr32/WLMI.lean#L120) | [`leanprover/lean4:v4.34.1`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-matroid-intersection-nr32/lean-toolchain) |

The Lean 4 declaration `WLMI.uniform_rational` covers all three answers and both operation bounds on the stated inputs. For rational matrices and weights, it also bounds intermediate bit lengths on every random tape, including rejected trials. The multitape simulation is a separate argument in the paper. OpenAI tools assisted with development, drafting and editing.

See the [verification section](main.pdf#page=66) and [proof sources at `c3d168765d78454c491ab5cd581886c3f1e038ca`](https://github.com/tomabou/math/tree/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-matroid-intersection-nr32). The commands below are for the specified snapshot. Check the [project instructions](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-matroid-intersection-nr32/README.md) for prerequisites, cache options and resource requirements.

Run in a new directory with Git, Lean and the project prerequisites installed. The replay may fetch dependencies and use substantial memory and disk space.

```sh
git clone https://github.com/tomabou/math.git proof-05444
cd proof-05444
git checkout --detach c3d168765d78454c491ab5cd581886c3f1e038ca
cd weighted-linear-matroid-intersection-nr32
bash replay.sh --release
```

## Editorial history

The proof links and replay instructions now use the consolidated [tomabou/math](../../README.md) repository. The Lean source files are unchanged.

This revision of [Hexagon 2612.05444v3](https://hexagonmath.org/2612.05444v3) restates the problem, running time and comparison with prior work in the abstract. The mathematical results and proof code are unchanged.

The previous revision was based on [Hexagon 2612.05444v2](https://hexagonmath.org/2612.05444v2). Expressed the expected cost per matrix entry in the abstract. Clarified the rational bit-length guarantee added in Theorem 1.2 of v2, distinguished the separate multitape simulation and updated the comparison and proof guide. The main theorem and Lean proof are unchanged.

[v1](https://hexagonmath.org/2612.05444v1) → [v2](https://hexagonmath.org/2612.05444v2) · Version 2 added Theorem 1.2 and Section 11 on polynomial intermediate bit lengths for rational inputs on every random tape.

## Building this edition

Keep the files in this directory together. See the [build instructions](README.md) for the modular sources. Run pdfLaTeX from the paper directory until references stabilize.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
```

## Preparation and attribution

OpenAI Codex assisted with developing the Lean formalization from a Japanese mathematical draft, writing the exposition, preparing reproducibility checks and revising the text. The Hexagon record also lists OpenAI ChatGPT. In Lean 4, WLMI.uniform_rational establishes correctness, termination, both operation bounds and the rational bit-length bound for one program. The multitape simulation is a separate mathematical argument. The interpretation of the cost model and the exposition require scholarly review.

The source article by Kazuki Matoya is available on [Hexagon](https://hexagonmath.org/2612.05444v2) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The editorial changes to the manuscript are listed above. The proof software and its dependencies retain their respective terms.
