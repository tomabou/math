# A Deterministic Algorithm for Edmonds' Problem with Coefficients of Rank at Most Two

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon 2612.09001](https://hexagonmath.org/2612.09001) · [PDF](main.pdf) · [TeX](main.tex) · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [CFF](../CITATION.cff)

## What the theorem guarantees

| Question | Result |
|---|---|
| Input representation | Explicit $n\times p$ affine matrix with $m$ variables. Variable coefficients have rank at most two. $N=1+n+p+m$ |
| Field and weights | Any field. The constant matrix is unrestricted |
| Output | Commutative rank, a minor of that order and an assignment making it nonzero, over an extension if needed |
| Randomness and guarantee | Deterministic |
| Cost model | Instruction count for the specified commands |
| Worst-case work | $O(N^{14})$ with a grid of $32(m+2)^3$ distinct elements or over the rationals. $O(N^{155})$ over arbitrary fields without a grid |
| Bit lengths and space | Intermediate sizes for the rational command are formalized. The Turing-machine analysis is separate |

## How it relates to other results

This algorithm takes explicit coefficient matrices and returns a rank, a minor and a witnessing point. [2612.12918](https://hexagonmath.org/2612.12918) gives a subcubic bound for factored rank-two inputs, with an extra scan for dense matrices. [2612.09187](https://hexagonmath.org/2612.09187) computes the rank for any fixed coefficient rank bound, with a polynomial depending on that bound.

[Compare the papers](../../hexagon/README.md) · [日本語で読む](../../hexagon/README.ja.md)

## From the paper to Lean

| Paper | Lean declaration | Toolchain |
|---|---|---|
| [Theorem 1](main.pdf#page=1) | [`SymbolicRank.edmonds_rank_two`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/edmonds-2r/lean/Edmonds.lean#L75) | [`leanprover/lean4:v4.28.0`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/edmonds-2r/lean/lean-toolchain) |

In Lean 4.28.0, `SymbolicRank.edmonds_rank_two` covers correct outputs, termination and instruction bounds for three commands, and intermediate sizes for the rational command. The Turing machine claims, the Python implementation and the extensions in Section 11 lie outside this theorem. OpenAI Codex assisted with the proofs, exposition, Python tests and editorial revision.

See the [verification section](main.pdf#page=20) and [proof sources at `c3d168765d78454c491ab5cd581886c3f1e038ca`](https://github.com/tomabou/math/tree/c3d168765d78454c491ab5cd581886c3f1e038ca/edmonds-2r). The commands below are for the specified snapshot. Check the [project instructions](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/edmonds-2r/README.md) for prerequisites, cache options and resource requirements.

Run in a new directory with Git, Lean and the project prerequisites installed. The replay may fetch dependencies and use substantial memory and disk space.

```sh
git clone https://github.com/tomabou/math.git proof-09001
cd proof-09001
git checkout --detach c3d168765d78454c491ab5cd581886c3f1e038ca
cd edmonds-2r
cd lean
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe cache get \
  $(grep -h '^import Mathlib\.' *.lean | cut -d' ' -f2 | sort -u)
bash recheck.sh
```

## Editorial history

The proof links and replay instructions now use the consolidated [tomabou/math](../../README.md) repository. The Lean source files are unchanged.

This revision of [Hexagon 2612.09001v3](https://hexagonmath.org/2612.09001v3) restates the problem, running time and comparison with prior work in the abstract. The mathematical results and proof code are unchanged.

The previous revision was based on [Hexagon 2612.09001v2](https://hexagonmath.org/2612.09001v2). Reframed the abstract around the read-twice identity test. Corrected the scope of the Lean result to include instruction counts and rational intermediate sizes. Clarified the input and grid assumptions and linked related work and Python examples. The main theorem and Lean proof are unchanged.

[v1](https://hexagonmath.org/2612.09001v1) → [v2](https://hexagonmath.org/2612.09001v2) · Version 2 expanded Section 13 to describe the instruction counts and intermediate sizes over the rationals alongside correctness.

## Building this edition

The manuscript is a self-contained pdfLaTeX file. Run pdfLaTeX from the paper directory until references stabilize.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
```

## Preparation and attribution

OpenAI Codex assisted with the exposition, figures, references, Python changes and tests, and the development of the Lean programs and proofs. It also helped revise the comparison with related work and clarify the scope of verification. The Lean theorem covers correctness, termination and instruction bounds for the specified commands, and intermediate sizes for the rational command. The Turing machine claims, the Python implementation and the extensions in Section 11 are outside that theorem.

The source article by Kazuki Matoya is available on [Hexagon](https://hexagonmath.org/2612.09001v2) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The editorial changes to the manuscript are listed above. The proof software and its dependencies retain their respective terms.
