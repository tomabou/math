# A Deterministic Algorithm for Graphic Matroid Parity

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon 2612.10384](https://hexagonmath.org/2612.10384) · [PDF](paper.pdf) · [TeX](paper.tex) · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [CFF](../CITATION.cff)

## What the theorem guarantees

| Question | Result |
|---|---|
| Input representation | Endpoints of $m$ edge pairs on $n\ge1$ vertices of an undirected multigraph |
| Field and weights | Unweighted graph. No matrix input |
| Output | A maximum number of pairs whose union is a forest |
| Randomness and guarantee | Deterministic |
| Cost model | Unit-cost arithmetic and comparisons |
| Worst-case work | $O(n+m\sqrt n\log(2n))$ for all densities |
| Bit lengths and space | The bound counts scalar operations |

## How it relates to other results

The [linear matroid parity algorithm](https://hexagonmath.org/2612.04817v1) takes a full-row-rank matrix of positive rank with paired columns. For a binary incidence matrix, delete one row per connected component to obtain independent rows. Its fixed finite field bound on a binary incidence representation is $O_\varepsilon(mr^{3/2+\varepsilon})$ for positive rank $r$ and $m$ pairs. The graphic algorithm works directly with endpoints, uses tree queries and achieves $O(n+m\sqrt n\log(2n))$ time on the original graph. Table 1 compares simplified instances.

[Compare the fourteen papers](https://github.com/tomabou/math/blob/main/hexagon/README.md) · [日本語で読む](https://github.com/tomabou/math/blob/main/hexagon/README.ja.md)

## From the paper to Lean

| Paper | Lean declaration | Toolchain |
|---|---|---|
| [Theorem 1.1](paper.pdf#page=1) | [`GMP.main`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/graphic-matroid-parity/GMP.lean#L70) | [`leanprover/lean4:v4.34.1`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/graphic-matroid-parity/lean-toolchain) |

Lean 4.34.1 and mathlib formalize a single procedure acting on a vertex count and four endpoint indices per edge pair. Theorem 1.1 counts scalar operations for this procedure and gives an optimal mask in original input order. The model and proof concern valid graph inputs. The independent small-instance solver and illustration scripts have no such time guarantee.

See the [verification section](paper.pdf#page=117) and [proof sources at `a9c74f3ff31b340994f0bbb70b8bc4939671ff82`](https://github.com/tomabou/math/tree/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/graphic-matroid-parity). The commands below are for the specified snapshot. Check the [project instructions](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/graphic-matroid-parity/README.md) for prerequisites, cache options and resource requirements.

Run in a new directory with Git, Lean and the project prerequisites installed. The replay may fetch dependencies and use substantial memory and disk space.

```sh
git clone https://github.com/tomabou/math.git proof-10384
cd proof-10384
git checkout --detach a9c74f3ff31b340994f0bbb70b8bc4939671ff82
cd graphic-matroid-parity
bash replay.sh --fresh
```

## Editorial history

This manuscript revises [Hexagon 2612.10384v1](https://hexagonmath.org/2612.10384v1). Contrasted the sparse running time with the cost of forming a fundamental matrix in the abstract. Added a reading guide and clarified the comparison across graph densities, the distinction between original and simplified sizes, and the links to verification materials. The main theorem and Lean proof are unchanged.

## Building this edition

The manuscript is a self-contained pdfLaTeX file. Run pdfLaTeX from the paper directory until references stabilize.

```sh
pdflatex -no-shell-escape -halt-on-error paper.tex
```

## Preparation and attribution

OpenAI Codex assisted extensively with mathematical development and checking, algorithm design and cost analysis, Lean proofs, drafting and editorial revision. The Lean 4 theorem GMP.main covers the specified execution, its optimal mask and scalar operation bound for valid inputs. The exposition, comparisons and performance of separate example programs require independent assessment.

The source article by Kazuki Matoya is available on [Hexagon](https://hexagonmath.org/2612.10384v1) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The editorial changes to the manuscript are listed above. The proof software and its dependencies retain their respective terms.
