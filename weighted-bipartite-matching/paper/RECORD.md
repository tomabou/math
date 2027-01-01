# Strongly Polynomial Weighted Bipartite Matching in $O(m\sqrt{n})$ Operations

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon 2612.05948](https://hexagonmath.org/2612.05948) · [PDF](main.pdf) · [TeX](main.tex) · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [CFF](../CITATION.cff)

## What the theorem guarantees

| Question | Result |
|---|---|
| Input representation | Bipartite graph with $n$ vertices and $m$ edge records |
| Field and weights | Arbitrary real weights |
| Output | A minimum-cost perfect matching or infeasibility, plus a maximum-weight matching of unrestricted size |
| Randomness and guarantee | Deterministic |
| Cost model | Unit-cost arithmetic and comparisons |
| Worst-case work | $O(1+m\sqrt n)$ |
| Bit lengths and space | Polynomial rational bit lengths with initially blank working memory |

## How it relates to other results

The [binary isolation paper](https://hexagonmath.org/2612.06996v1) keeps the price and direction routines and replaces the two unweighted searches with binary costs and forest contraction. It gives $O_\varepsilon(1+m^{1+\varepsilon})$ operations for fixed positive slack and recovers this paper's bound in Corollary 9. The present paper develops the dynamic routines.

[Compare the papers](../../hexagon/README.md) · [日本語で読む](../../hexagon/README.ja.md)

## From the paper to Lean

| Paper | Lean declaration | Toolchain |
|---|---|---|
| [Theorem 1](main.pdf#page=1) | [`WM.weighted_bipartite_matching_full`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-bipartite-matching/BitBound/Main.lean#L42) | [`leanprover/lean4:v4.24.0`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-bipartite-matching/lean-toolchain) |

Lean 4 proves correctness and the operation count for all initial workspaces. The polynomial bound on rational trace entries assumes blank initial memory. The executable checks exercise the elementary branch, which the program selects on feasible internal inputs of at most $2^{7600}$ edges. AI tools assisted with development, drafting and editing. The replay concerns formal declarations.

See the [verification section](main.pdf#page=25) and [proof sources at `c3d168765d78454c491ab5cd581886c3f1e038ca`](https://github.com/tomabou/math/tree/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-bipartite-matching). The commands below are for the specified snapshot. Check the [project instructions](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-bipartite-matching/README.md) for prerequisites, cache options and resource requirements.

Run in a new directory with Git, Lean and the project prerequisites installed. The replay may fetch dependencies and use substantial memory and disk space.

```sh
git clone https://github.com/tomabou/math.git proof-05948
cd proof-05948
git checkout --detach c3d168765d78454c491ab5cd581886c3f1e038ca
cd weighted-bipartite-matching
bash scripts/cache.sh && bash verify.sh
```

## Editorial history

The proof links and replay instructions now use the consolidated [tomabou/math](../../README.md) repository. The Lean source files are unchanged.

This revision of [Hexagon 2612.05948v3](https://hexagonmath.org/2612.05948v3) restates the problem, running time and comparison with prior work in the abstract. The mathematical results and proof code are unchanged.

The previous revision was based on [Hexagon 2612.05948v2](https://hexagonmath.org/2612.05948v2). Compared the operation bound with classical unweighted matching in the abstract. Diagrammed the two unweighted searches and their replacements in binary isolation. Clarified the initial memory assumption for rational sizes, the internal size threshold and the link to 2612.05444v2. The main theorem and Lean proof are unchanged.

[v1](https://hexagonmath.org/2612.05948v1) → [v2](https://hexagonmath.org/2612.05948v2) · Version 2 added a front-page link to the Lean 4 repository.

## Building this edition

Keep the files in this directory together. See the [build instructions](README.md) for the modular sources. Run pdfLaTeX from the paper directory until references stabilize.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
```

## Preparation and attribution

AI tools assisted with the mathematical development, Lean formalization, manuscript preparation and consistency checks. OpenAI Codex assisted with this editorial revision. The Lean 4 theorem WM.weighted_bipartite_matching_full proves termination, optimality, and the unit-cost operation bound independently of initial scratch memory. Its rational encoding bound assumes a blank initial store. Tests of the small branch cover a specialization of the same program. They do not benchmark the dynamic branch or verify the prose.

The source article by Kazuki Matoya is available on [Hexagon](https://hexagonmath.org/2612.05948v2) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The editorial changes to the manuscript are listed above. The proof software and its dependencies retain their respective terms.
