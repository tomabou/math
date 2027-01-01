# Fast Witness Recovery for Weighted Linear Delta-Matroid Intersection

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon 2612.09200](https://hexagonmath.org/2612.09200) · [PDF](main.pdf) · [TeX](main.tex) · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [CFF](../CITATION.cff)

## What the theorem guarantees

| Question | Result |
|---|---|
| Input representation | Two linear delta-matroids on $N>0$ elements. For projections include both private dimensions and the additional index |
| Field and weights | Any common field. Signed integer weights |
| Output | An optimal common feasible set with high probability when one exists, with both witnesses for projections |
| Randomness and guarantee | Every returned set is feasible. A single failure leaves feasibility undecided |
| Cost model | Nonuniform unit-cost arithmetic and comparisons. Square multiplication costs $O(b^\omega)$, $\omega\ge2$ |
| Worst-case work | $\widetilde O(N^{\omega-1}(N+\sum_e \lvert w_e\rvert))$ per tape |
| Bit lengths and space | The cost depends on weight magnitudes. No general bit bound is inferred |

## How it relates to other results

The [deterministic algorithm](https://hexagonmath.org/2612.04675v2) handles ordered-field weights and alternating matrices in $O(m^5)$ operations and $O(m^3)$ words, counting private indices and one extra index in $m$. The randomized method here allows a nonzero diagonal in characteristic two and a near-matrix-multiplication path bound for small integer weights. A single failure cannot certify infeasibility.

[Compare the papers](../../hexagon/README.md) · [日本語で読む](../../hexagon/README.ja.md)

## From the paper to Lean

| Paper | Lean declaration | Toolchain |
|---|---|---|
| [Theorem 1](main.pdf#page=2) | [`Delta.weighted_delta_intersection`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/deltamatroid-intersection/Delta/Main.lean#L50) | [`leanprover/lean4:v4.37.1`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/deltamatroid-intersection/lean-toolchain) |

Lean 4.37.1 and mathlib formalize the feasibility guarantee, probability of a correct answer and worst-case path length for the same finite program. Construction time, program size, space, bit complexity and the running time of the Python examples fall outside this theorem. The projected version also returns the private witnesses.

See the [verification section](main.pdf#page=22) and [proof sources at `c3d168765d78454c491ab5cd581886c3f1e038ca`](https://github.com/tomabou/math/tree/c3d168765d78454c491ab5cd581886c3f1e038ca/deltamatroid-intersection). The commands below are for the specified snapshot. Check the [project instructions](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/deltamatroid-intersection/README.md) for prerequisites, cache options and resource requirements.

Run in a new directory with Git, Lean and the project prerequisites installed. The replay may fetch dependencies and use substantial memory and disk space.

```sh
git clone https://github.com/tomabou/math.git proof-09200
cd proof-09200
git checkout --detach c3d168765d78454c491ab5cd581886c3f1e038ca
cd deltamatroid-intersection
bash scripts/verify.sh
```

## Editorial history

The proof links and replay instructions now use the consolidated [tomabou/math](../../README.md) repository. The Lean source files are unchanged.

This revision of [Hexagon 2612.09200v2](https://hexagonmath.org/2612.09200v2) restates the problem, running time and comparison with prior work in the abstract. The mathematical results and proof code are unchanged.

The previous revision was based on [Hexagon 2612.09200v1](https://hexagonmath.org/2612.09200v1). Used the triangle example to motivate witness recovery in the abstract. Clarified the success guarantee, the meaning of a failed trial and the projected-input cost model. Linked the public proof revision and the triangle example. The main theorem and Lean proof are unchanged.

## Building this edition

The manuscript is a self-contained pdfLaTeX file. Run pdfLaTeX from the paper directory until references stabilize.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
```

## Preparation and attribution

OpenAI Codex assisted with mathematical development, Lean formalization, verification runs, drafting and editorial revision. Lean 4 proves feasibility, success probability and worst-case cost in a nonuniform program model, with a separate projected-input corollary. The Python implementation, exposition and comparisons with prior work require separate assessment.

The source article by Kazuki Matoya is available on [Hexagon](https://hexagonmath.org/2612.09200v1) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The editorial changes to the manuscript are listed above. The proof software and its dependencies retain their respective terms.
