# Strongly Polynomial Weighted Bipartite Matching in $O_\varepsilon(m^{1+\varepsilon})$ Operations by Binary Isolation

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon 2612.06996](https://hexagonmath.org/2612.06996) · [PDF](main.pdf) · [TeX](main.tex) · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [CFF](../CITATION.cff)

## What the theorem guarantees

| Question | Result |
|---|---|
| Input representation | Bipartite graph given by $m$ edge records |
| Field and weights | Arbitrary real weights |
| Output | A minimum-cost perfect matching or infeasibility, plus a maximum-weight matching of unrestricted size |
| Randomness and guarantee | Deterministic. A program for each fixed $\varepsilon>0$ |
| Cost model | Unit-cost arithmetic, comparisons and data access |
| Worst-case work | $O_\varepsilon(1+m^{1+\varepsilon})$. The choice of program depends on $\varepsilon$ |
| Bit lengths and space | For rational input of length $B$, $O_\varepsilon((B+1)^{10})$ bits per trace entry, $O_\varepsilon((B+1)^{11})$ in total, with repetitions |

## How it relates to other results

The [earlier bipartite algorithm](https://hexagonmath.org/2612.05948v2) supplies dynamic price and direction queries. Initializing demands and recovering a matching by binary isolation remove the two unweighted searches. The [general-graph paper](https://hexagonmath.org/2612.09194v1) adapts the routines to transportation. Its expected and worst-case bounds concern a different, randomized algorithm.

[Compare the papers](../../hexagon/README.md) · [日本語で読む](../../hexagon/README.ja.md)

## From the paper to Lean

| Paper | Lean declaration | Toolchain |
|---|---|---|
| [Theorem 1](main.pdf#page=1) | [`WM.weighted_bipartite_matching_strong`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-bipartite-matching-near-linear/BinaryNear/Main.lean#L312) | [`leanprover/lean4:v4.24.0`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-bipartite-matching-near-linear/lean-toolchain) |

Lean 4 establishes both optimal answers, the unit-cost bound and the rational trace bounds on the same program. The program depends on the fixed exponent slack. Every feasible simple subproblem with at most $2^{7600}$ edges takes the elementary branch. The small checks do not benchmark the dynamic procedure. OpenAI tools assisted with development, drafting and editing.

See the [verification section](main.pdf#page=19) and [proof sources at `c3d168765d78454c491ab5cd581886c3f1e038ca`](https://github.com/tomabou/math/tree/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-bipartite-matching-near-linear). The commands below are for the specified snapshot. Check the [project instructions](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-bipartite-matching-near-linear/README.md) for prerequisites, cache options and resource requirements.

Run in a new directory with Git, Lean and the project prerequisites installed. The replay may fetch dependencies and use substantial memory and disk space.

```sh
git clone https://github.com/tomabou/math.git proof-06996
cd proof-06996
git checkout --detach c3d168765d78454c491ab5cd581886c3f1e038ca
cd weighted-bipartite-matching-near-linear
bash scripts/cache.sh && bash verify-binary.sh
```

## Editorial history

The proof links and replay instructions now use the consolidated [tomabou/math](../../README.md) repository. The Lean source files are unchanged.

This revision of [Hexagon 2612.06996v2](https://hexagonmath.org/2612.06996v2) restates the problem, running time and comparison with prior work in the abstract. The mathematical results and proof code are unchanged.

The previous revision was based on [Hexagon 2612.06996v1](https://hexagonmath.org/2612.06996v1). Introduced binary isolation in the abstract using a complete bipartite graph with zero costs. Explained how binary isolation replaces two searches, why the program depends on the exponent slack, and when the elementary routine applies. Identified the routines reused in general graphs. The main theorem and Lean proof are unchanged.

## Building this edition

Keep the files in this directory together. See the [build instructions](README.md) for the modular sources. Run pdfLaTeX from the paper directory until references stabilize.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
```

## Preparation and attribution

OpenAI tools including Codex assisted with mathematical reasoning, Lean formalization, literature searches, drafting and consistency checks. OpenAI Codex assisted with this editorial revision. The Lean 4 theorem WM.weighted_bipartite_matching_strong verifies correctness, unit-cost work and rational trace lengths for one program chosen for each positive exponent slack. It does not certify the compiler or the prose. The small-instance checks do not measure the asymptotic running time.

The source article by Kazuki Matoya is available on [Hexagon](https://hexagonmath.org/2612.06996v1) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The editorial changes to the manuscript are listed above. The proof software and its dependencies retain their respective terms.
