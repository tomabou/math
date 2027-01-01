# A Deterministic Strongly Polynomial Algorithm for Weighted Linear Delta-Matroid Intersection

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon 2612.04675](https://hexagonmath.org/2612.04675) · [PDF](paper.pdf) · [TeX](paper.tex) · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [CFF](../CITATION.cff)

## What the theorem guarantees

| Question | Result |
|---|---|
| Input representation | Two twisted projections of alternating matrices. $N=1+n+x+y$ counts the public and both private dimensions plus one |
| Field and weights | One common field, including characteristic two. Weights in a possibly different ordered field |
| Output | A heaviest common feasible set with both projection witnesses or infeasibility |
| Randomness and guarantee | Deterministic |
| Cost model | Unit-cost arithmetic, comparisons and array operations |
| Worst-case work | $O(N^5)$ independently of weight magnitudes |
| Bit lengths and space | $O(N^3)$ words including the input. General bit complexity is outside the claim |

## How it relates to other results

[Fast Witness Recovery](https://hexagonmath.org/2612.09200v1) allows a nonzero diagonal in characteristic two and achieves a near-matrix-multiplication path bound for small integer weights in a nonuniform randomized model. Here alternating matrices admit a deterministic answer for weights in any ordered field, with a weight-independent operation count and an explicit space bound. Both methods return both private witnesses.

[Compare the papers](../../hexagon/README.md) · [日本語で読む](../../hexagon/README.ja.md)

## From the paper to Lean

| Paper | Lean declaration | Toolchain |
|---|---|---|
| [Theorem 1.1](paper.pdf#page=2) | [`LDMI.weighted_ldmi`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-delta-matroid-intersection/LDMI/Main.lean#L22) | [`leanprover/lean4:v4.28.0`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-delta-matroid-intersection/lean-toolchain) |

Lean 4.28.0 and mathlib formalize the deterministic execution, its operation trace and its space charge including the input. Correctness requires alternating matrices, also in characteristic two. The cost model counts exact arithmetic, comparisons and array operations. The space bound excludes proof objects and the Lean runtime heap. There is no general bit-complexity claim.

See the [verification section](paper.pdf#page=33) and [proof sources at `c3d168765d78454c491ab5cd581886c3f1e038ca`](https://github.com/tomabou/math/tree/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-delta-matroid-intersection). The commands below are for the specified snapshot. Check the [project instructions](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-delta-matroid-intersection/README.md) for prerequisites, cache options and resource requirements.

Run in a new directory with Git, Lean and the project prerequisites installed. The replay may fetch dependencies and use substantial memory and disk space.

```sh
git clone https://github.com/tomabou/math.git proof-04675
cd proof-04675
git checkout --detach c3d168765d78454c491ab5cd581886c3f1e038ca
cd weighted-linear-delta-matroid-intersection
bash scripts/verify.sh
```

## Editorial history

The proof links and replay instructions now use the consolidated [tomabou/math](../../README.md) repository. The Lean source files are unchanged.

This revision of [Hexagon 2612.04675v3](https://hexagonmath.org/2612.04675v3) restates the problem, running time and comparison with prior work in the abstract. The mathematical results and proof code are unchanged.

The previous revision was based on [Hexagon 2612.04675v2](https://hexagonmath.org/2612.04675v2). Explained how the same operation bound handles unit and signed weights in the abstract. Aligned the manuscript title and author name with Hexagon. Clarified the unit-cost meaning of strong polynomiality and compared the algorithm with randomized recovery for integer weights. The main theorem and Lean proof are unchanged.

[v1](https://hexagonmath.org/2612.04675v1) → [v2](https://hexagonmath.org/2612.04675v2) · The v2 PDF used the shorter heading “Weighted Linear Delta-Matroid Intersection in Lean”.

## Building this edition

The manuscript is a self-contained pdfLaTeX file. Run pdfLaTeX from the paper directory until references stabilize.

```sh
pdflatex -no-shell-escape -halt-on-error paper.tex
```

## Preparation and attribution

AI tools assisted with the mathematical arguments, Lean development, manuscript preparation and consistency checks. OpenAI Codex assisted with this editorial revision. The Lean 4 theorem LDMI.weighted_ldmi proves a unique execution and operation and space bounds, with correctness for alternating inputs. The parity corollary, rational weight encoding discussion and comparisons with other work are separate from that theorem.

The source article by Kazuki Matoya is available on [Hexagon](https://hexagonmath.org/2612.04675v2) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The editorial changes to the manuscript are listed above. The proof software and its dependencies retain their respective terms.
