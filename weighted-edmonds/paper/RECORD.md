# A Strongly Polynomial Algorithm for Weighted Edmonds' Problem with Bounded Coefficient Rank

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon 2612.10471](https://hexagonmath.org/2612.10471) · [PDF](main.pdf) · [TeX](main.tex) · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [CFF](../CITATION.cff)

## What the theorem guarantees

| Question | Result |
|---|---|
| Input representation | $n\times n$ affine matrix with $m$ variables. Variable coefficients have rank at most a fixed $d$ |
| Field and weights | Any field. Signed integer variable weights. The constant matrix is unrestricted |
| Output | Maximum weight of a nonzero determinant monomial or a separate flag if the determinant is identically zero. A separate theorem recovers an optimal exponent and an exposing vector |
| Randomness and guarantee | Deterministic. Existence of a finite program for each fixed $d$ |
| Cost model | Elementary operations independent of the weight magnitudes |
| Worst-case work | At most $(n+m+2)^{c_d}$ for the degree problem |
| Bit lengths and space | Polynomial rational intermediate bit lengths. The formalization gives no practical exponent or extracted solver |

## How it relates to other results

This paper optimizes signed integer weights of determinant monomials in a square pencil. At zero weights it tests whether the matrix has full rank. [2612.09187](https://hexagonmath.org/2612.09187) also handles rectangular inputs and computes the rank even in the singular case. [2612.12918](https://hexagonmath.org/2612.12918) recovers a point and a minor for coefficient ranks at most two.

[Compare the papers](../../hexagon/README.md) · [日本語で読む](../../hexagon/README.ja.md)

## From the paper to Lean

| Paper | Lean declaration | Toolchain |
|---|---|---|
| [Theorem 1.1](main.pdf#page=1) | [`WeightedEdmonds.strong_degree`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-edmonds/WeightedEdmonds.lean#L20) | [`leanprover/lean4:v4.28.0`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-edmonds/lean-toolchain) |

In Lean 4.28.0, `WeightedEdmonds.strong_degree` covers the degree, operation count and rational bit bounds. In `checks/Witness.lean`, `Isolation.Expose.chronological` covers exponent recovery and an exposing weight vector. Neither requires outputting the coefficient. These are existence results for each fixed rank bound. OpenAI Codex assisted with the argument, formal proofs, literature search and editorial revision.

See the [verification section](main.pdf#page=47) and [proof sources at `a9c74f3ff31b340994f0bbb70b8bc4939671ff82`](https://github.com/tomabou/math/tree/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-edmonds). The commands below are for the specified snapshot. Check the [project instructions](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-edmonds/README.md) for prerequisites, cache options and resource requirements.

Run in a new directory with Git, Lean and the project prerequisites installed. The replay may fetch dependencies and use substantial memory and disk space.

```sh
git clone https://github.com/tomabou/math.git proof-10471
cd proof-10471
git checkout --detach a9c74f3ff31b340994f0bbb70b8bc4939671ff82
cd weighted-edmonds
lake exe cache get
bash scripts/verify.sh --replay
```

## Editorial history

This revision of [Hexagon 2612.10471v2](https://hexagonmath.org/2612.10471v2) restates the problem, running time and comparison with prior work in the abstract. The mathematical results and proof code are unchanged.

The previous revision was based on [Hexagon 2612.10471v1](https://hexagonmath.org/2612.10471v1). Opened the abstract with the example in characteristic two. Separated the degree theorem from exponent recovery, added a signed-weight example and clarified the scope of the existence proof and its verification. The main theorem and Lean proof are unchanged.

## Building this edition

The manuscript is a self-contained pdfLaTeX file. Run pdfLaTeX from the paper directory until references stabilize.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
```

## Preparation and attribution

OpenAI Codex was used extensively to develop the mathematical arguments, construct and check the Lean formalization, search the literature, and draft and revise the manuscript. It helped with the signed-weight example and the editorial comparison of outputs and related methods. The main Lean theorem proves the degree result, operation count and rational bit bounds. A separate theorem covers recovery of an optimal exponent and an exposing weight vector. The development gives an existence proof for each fixed rank bound and does not supply an executable solver.

The source article by Kazuki Matoya is available on [Hexagon](https://hexagonmath.org/2612.10471v1) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The editorial changes to the manuscript are listed above. The proof software and its dependencies retain their respective terms.
