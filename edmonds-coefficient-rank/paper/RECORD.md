# A Deterministic Polynomial-Time Algorithm for Edmonds' Problem with Bounded Coefficient Rank

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon 2612.09187](https://hexagonmath.org/2612.09187) · [PDF](main.pdf) · [TeX](main.tex) · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [CFF](../CITATION.cff)

## What the theorem guarantees

| Question | Result |
|---|---|
| Input representation | Rectangular affine matrix. Variable coefficients have rank at most a fixed $d$ |
| Field and weights | Any field. The constant matrix is unrestricted |
| Output | Commutative rank, hence also a determinant identity test for square matrices |
| Randomness and guarantee | Deterministic. Both the test family and the polynomial can depend on $d$ |
| Cost model | Arithmetic operations, indexing and array access. A separate binary model covers rational inputs |
| Worst-case work | Polynomial for fixed $d$. The local search from the chosen center changes fewer than $L(d)$ coordinates |
| Bit lengths and space | Polynomial intermediate lengths and binary arithmetic cost over the rationals for fixed $d$ |

## How it relates to other results

For any fixed coefficient rank bound, this paper returns the commutative rank. At rank bound two, [2612.09001](https://hexagonmath.org/2612.09001) and [2612.12918](https://hexagonmath.org/2612.12918) also recover a point and a minor. On square inputs [2612.10471](https://hexagonmath.org/2612.10471) instead optimizes the weight of a determinant monomial.

[Compare the papers](../../hexagon/README.md) · [日本語で読む](../../hexagon/README.ja.md)

## From the paper to Lean

| Paper | Lean declaration | Toolchain |
|---|---|---|
| [Theorem 1](main.pdf#page=1) | [`BoundedRank.fixed_coefficient_rank`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/edmonds-coefficient-rank/Main.lean#L59) | [`leanprover/lean4:v4.28.0`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/edmonds-coefficient-rank/lean-toolchain) |

The Lean 4.28.0 declaration `BoundedRank.fixed_coefficient_rank` covers the arithmetic and binary algorithms, including rational bit bounds. Index operations and array access keep unit cost. The proof in Section 7 describes a finite preparation procedure for the tests. The Lean theorem fixes these data before charging the search. The span argument in Section 11 is separate. OpenAI Codex assisted with the Lean proofs, manuscript, translation, examples and editorial revision.

See the [verification section](main.pdf#page=27) and [proof sources at `a9c74f3ff31b340994f0bbb70b8bc4939671ff82`](https://github.com/tomabou/math/tree/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/edmonds-coefficient-rank). The commands below are for the specified snapshot. Check the [project instructions](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/edmonds-coefficient-rank/README.md) for prerequisites, cache options and resource requirements.

Run in a new directory with Git, Lean and the project prerequisites installed. The replay may fetch dependencies and use substantial memory and disk space.

```sh
git clone https://github.com/tomabou/math.git proof-09187
cd proof-09187
git checkout --detach a9c74f3ff31b340994f0bbb70b8bc4939671ff82
cd edmonds-coefficient-rank
bash scripts/verify.sh --cache
```

## Editorial history

This revision of [Hexagon 2612.09187v3](https://hexagonmath.org/2612.09187v3) restates the problem, running time and comparison with prior work in the abstract. The mathematical results and proof code are unchanged.

The previous revision was based on [Hexagon 2612.09187v2](https://hexagonmath.org/2612.09187v2). Contrasted the origin with the chosen center in the abstract. Specified the strict bound of fewer than L(d) changed coordinates. Clarified dependence on d and distinguished rank computation from witness recovery and optimization. The main theorem and Lean proof are unchanged.

[v1](https://hexagonmath.org/2612.09187v1) → [v2](https://hexagonmath.org/2612.09187v2) · Version 2 added a reading guide for the common center argument in Sections 6 and 7.

## Building this edition

The manuscript is a self-contained pdfLaTeX file. The [Japanese companion](main-ja.pdf) translates the English v2 edition. Run pdfLaTeX from the paper directory until references stabilize.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
```

## Preparation and attribution

OpenAI Codex helped develop the Lean proofs, draft and revise the manuscript from the supplied mathematical argument, check references, prepare the Japanese translation and formalize additional examples. It also assisted with this editorial revision. The Lean theorem covers the rank algorithm and its operation and rational bit bounds for each fixed coefficient rank bound. The span argument in Section 11 is outside that theorem.

The source article by Kazuki Matoya is available on [Hexagon](https://hexagonmath.org/2612.09187v2) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The editorial changes to the manuscript are listed above. The proof software and its dependencies retain their respective terms.
