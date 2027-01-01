# A Deterministic Subcubic Algorithm for Edmonds' Problem with Rank-Two Coefficients

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon 2612.12918](https://hexagonmath.org/2612.12918) · [PDF](main.pdf) · [TeX](main.tex) · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [CFF](../CITATION.cff)

## What the theorem guarantees

| Question | Result |
|---|---|
| Input representation | $n\times p$ affine matrix with $m$ rank-at-most-two variable coefficients in factored form. $N=1+n+p+m$ |
| Field and weights | Any field. The constant matrix is unrestricted |
| Output | Theorem 1.1(i) returns rank, a maximizing assignment and a minor. Part (ii) finds the lexicographically least rank-preserving support and can recover the assignment, minor, exponents and coefficient of a corresponding nonzero term. The uniform Lean theorem covers rank and support |
| Randomness and guarantee | Deterministic for fixed $\varepsilon>0$. No supplied grid |
| Cost model | Unit-cost arithmetic, comparisons, indexing and array operations |
| Worst-case work | Part (i) $O_\varepsilon(N^{2.995+\varepsilon})$, subcubic for $0<\varepsilon<0.005$. Part (ii) $O_\varepsilon(N^{3.5+\varepsilon})$. Dense input adds $O((1+m)np+N)$ and can require cubic work |
| Bit lengths and space | Polynomial intermediate bit lengths over the rationals for both uniform modes |

## How it relates to other results

This paper speeds up rank and witness recovery for factored rank-two inputs. For the explicit matrices of [2612.09001](https://hexagonmath.org/2612.09001), reading and factoring the coefficients can cost cubic time. [2612.09187](https://hexagonmath.org/2612.09187) allows any fixed rank bound. [2612.10471](https://hexagonmath.org/2612.10471) optimizes the weight of a determinant monomial, a different objective from lexicographic support recovery.

[Compare the papers](../../hexagon/README.md) · [日本語で読む](../../hexagon/README.ja.md)

## From the paper to Lean

| Paper | Lean declaration | Toolchain |
|---|---|---|
| [Theorem 1.1](main.pdf#page=1) | [`Rank2.compiled`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/rank2-edmonds/Rank2/Compiled.lean#L24) | [`leanprover/lean4:v4.34.1`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/rank2-edmonds/lean-toolchain) |

The uniform Lean 4.34.1 theorem `Rank2.compiled` covers rank and the lexicographically least support, work and rational bit bounds. Separate programs indexed by input shape recover explicit witnesses. The sharper rectangular and output-sensitive bounds and the applications in Section 10 have mathematical proofs in the paper. OpenAI Codex assisted with the algorithms, proofs, translation and editorial revision.

See the [verification section](main.pdf#page=128) and [proof sources at `a9c74f3ff31b340994f0bbb70b8bc4939671ff82`](https://github.com/tomabou/math/tree/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/rank2-edmonds). The commands below are for the specified snapshot. Check the [project instructions](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/rank2-edmonds/README.md) for prerequisites, cache options and resource requirements.

Run in a new directory with Git, Lean and the project prerequisites installed. The replay may fetch dependencies and use substantial memory and disk space.

```sh
git clone https://github.com/tomabou/math.git proof-12918
cd proof-12918
git checkout --detach a9c74f3ff31b340994f0bbb70b8bc4939671ff82
cd rank2-edmonds
bash verify.sh
```

## Editorial history

This revision of [Hexagon 2612.12918v2](https://hexagonmath.org/2612.12918v2) restates the problem, running time and comparison with prior work in the abstract. The mathematical results and proof code are unchanged.

The previous revision was based on [Hexagon 2612.12918v1](https://hexagonmath.org/2612.12918v1). Compared the cubic dense scan and subcubic factored bound in the abstract. Distinguished factored and dense inputs, rank and least-support costs, uniform Lean guarantees and separate witness results. Added links to examples and verification steps. The main theorem and Lean proof are unchanged.

## Building this edition

The manuscript is a self-contained pdfLaTeX file. Run pdfLaTeX from the paper directory until references stabilize.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
```

## Preparation and attribution

OpenAI Codex, including parallel agents, assisted with algorithms and proofs, Lean formalization, manuscript preparation and translation, literature searches, reference checks and this editorial revision. The uniform Lean theorem covers the rank and lexicographically least support, work and rational bit bounds. Separate Lean results for programs indexed by input dimensions address explicit witnesses. The sharper rectangular and output-sensitive estimates and the combinatorial applications have mathematical proofs in the manuscript. Supplementary experiments test small instances.

The source article by Kazuki Matoya is available on [Hexagon](https://hexagonmath.org/2612.12918v1) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The editorial changes to the manuscript are listed above. The proof software and its dependencies retain their respective terms.
