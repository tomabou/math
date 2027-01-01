# A Strongly Polynomial Las Vegas Algorithm for Weighted Matching in General Graphs

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon 2612.09194](https://hexagonmath.org/2612.09194) · [PDF](main.pdf) · [TeX](main.tex) · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [CFF](../CITATION.cff)

## What the theorem guarantees

| Question | Result |
|---|---|
| Input representation | General graph with $n$ vertices and $m$ edge records |
| Field and weights | Arbitrary real weights |
| Output | A maximum-weight matching and a minimum-cost perfect matching or a report that no perfect matching exists |
| Randomness and guarantee | Las Vegas. Every random tape gives correct answers. Fix $\varepsilon>0$ |
| Cost model | Unit-cost arithmetic and comparisons |
| Worst-case work | $O_\varepsilon(1+mn^{1+\varepsilon})$ on every tape |
| Expected work | $O_\varepsilon(1+mn^{1/2+\varepsilon})$ |
| Bit lengths and space | For rational input of length $B$, $O_\varepsilon((B+1)^{19})$ bits per trace entry, $O_\varepsilon((B+1)^{21})$ in total, with repetitions |

## How it relates to other results

For bipartite graphs the deterministic bounds of [2612.05948v2](https://hexagonmath.org/2612.05948v2) and [2612.06996v1](https://hexagonmath.org/2612.06996v1) remain available. The general-graph algorithm reuses the latter library for transportation during price updates. It handles odd sets in the original graph and has separate expected and worst-case operation bounds.

[Compare the papers](../../hexagon/README.md) · [日本語で読む](../../hexagon/README.ja.md)

## From the paper to Lean

| Paper | Lean declaration | Toolchain |
|---|---|---|
| [Theorem 1](main.pdf#page=8) | [`GM.main`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-matching/GeneralMatching/Main.lean#L37) | [`leanprover/lean4:v4.24.0`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-matching/lean-toolchain) |

Lean 4 verifies exact answers on every random tape, the expected and worst-case operation counts and rational bit lengths for one program under the specified evaluator. The arithmetic trace records repeated occurrences. It gives no bit running time or floating-point accuracy guarantee. OpenAI tools assisted with manuscript preparation and editing.

See the [verification section](main.pdf#page=31) and [proof sources at `c3d168765d78454c491ab5cd581886c3f1e038ca`](https://github.com/tomabou/math/tree/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-matching). The commands below are for the specified snapshot. Check the [project instructions](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-matching/README.md) for prerequisites, cache options and resource requirements.

Run in a new directory with Git, Lean and the project prerequisites installed. The replay may fetch dependencies and use substantial memory and disk space.

```sh
git clone https://github.com/tomabou/math.git proof-09194
cd proof-09194
git checkout --detach c3d168765d78454c491ab5cd581886c3f1e038ca
cd weighted-matching
bash scripts/cache.sh && bash scripts/verify.sh
```

## Editorial history

The proof links and replay instructions now use the consolidated [tomabou/math](../../README.md) repository. The Lean source files are unchanged.

This revision of [Hexagon 2612.09194v2](https://hexagonmath.org/2612.09194v2) restates the problem, running time and comparison with prior work in the abstract. The mathematical results and proof code are unchanged.

The previous revision was based on [Hexagon 2612.09194v1](https://hexagonmath.org/2612.09194v1). Restored the author information and completed the abstract with a four-cycle example. Distinguished expected and worst-case costs, clarified rational trace lengths and linked the public proof snapshot. The main theorem and Lean proof are unchanged.

## Building this edition

Keep the files in this directory together. See the [build instructions](README.md) for the modular sources. The [Japanese edition](main-ja.pdf) uses XeLaTeX. Run pdfLaTeX from the paper directory until references stabilize.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
```

## Preparation and attribution

The earlier Hexagon record lists OpenAI ChatGPT and the original manuscript credits OpenAI Codex for assistance with preparation. OpenAI Codex also assisted with this editorial revision. In Lean 4, GM.main relates the two exact answers to the expected and worst-case operation counts, trace and rational bit-length bounds for one program. The theorem concerns a specified evaluator. It does not check the exposition, bound bit running time or certify a compiler.

The source article by Kazuki Matoya is available on [Hexagon](https://hexagonmath.org/2612.09194v1) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The editorial changes to the manuscript are listed above. The proof software and its dependencies retain their respective terms.
