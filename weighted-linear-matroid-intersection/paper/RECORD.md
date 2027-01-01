# Deterministic Weighted Linear Matroid Intersection on a Word RAM

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon 2612.04348](https://hexagonmath.org/2612.04348) · [PDF](main.pdf) · [TeX](main.tex) · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [CFF](../CITATION.cff)

## What the theorem guarantees

| Question | Result |
|---|---|
| Input representation | Two full-row-rank $r\times N$ matrices with $1\le r\le N$ |
| Field and weights | Fixed finite field $F$. Signed integer weights of magnitude at most $(N+2)^d$ for a fixed nonnegative integer $d$ |
| Output | A heaviest common basis in the original labels or a report of infeasibility |
| Randomness and guarantee | Deterministic |
| Cost model | Scalar word RAM including movement, retries and control flow |
| Worst-case work | $O_{F,d,\varepsilon}(Nr^{3/2+\varepsilon})$ instructions for fixed $\varepsilon>0$ |
| Bit lengths and space | Logarithmic word length |

## How it relates to other results

The [arbitrary-field algorithm](https://hexagonmath.org/2612.05444v2) permits real weights and also optimizes common independent sets. It gives an expected arithmetic operation count and a separate worst-case bound. The present result concerns a size-r common basis, polynomially bounded signed integer weights and deterministic instructions on logarithmic words.

[Compare the papers](../../hexagon/README.md) · [日本語で読む](../../hexagon/README.ja.md)

## From the paper to Lean

| Paper | Lean declaration | Toolchain |
|---|---|---|
| [Theorem 1](main.pdf#page=2) | [`WMI.deterministic_word_ram`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-matroid-intersection/WMI/DeterministicWordRAM.lean#L18) | [`leanprover/lean4:v4.34.1`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-matroid-intersection/lean-toolchain) |

Lean 4 verifies one scalar word RAM program for a fixed finite field encoding, a fixed polynomial weight bound and positive exponent slack. It checks the answer, word width and instruction count for the same execution. Full row rank is a promise. The input supplies no basis witnesses. AI tools assisted with proof development, drafting and editing. The correspondence between prose and definitions requires separate review.

See the [verification section](main.pdf#page=18) and [proof sources at `c3d168765d78454c491ab5cd581886c3f1e038ca`](https://github.com/tomabou/math/tree/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-matroid-intersection). The commands below are for the specified snapshot. Check the [project instructions](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-matroid-intersection/README.md) for prerequisites, cache options and resource requirements. The [original word-ram-v1 sources](https://github.com/tomabou/math/tree/c3d168765d78454c491ab5cd581886c3f1e038ca) are preserved in the Git history.

Run in a new directory with Git, Lean and the project prerequisites installed. The replay may fetch dependencies and use substantial memory and disk space.

```sh
git clone https://github.com/tomabou/math.git proof-04348
cd proof-04348
git checkout --detach c3d168765d78454c491ab5cd581886c3f1e038ca
cd weighted-linear-matroid-intersection
lake exe cache get  # optional
bash replay.sh --release
```

## Editorial history

The proof links and replay instructions now use the consolidated [tomabou/math](../../README.md) repository. The Lean source files are unchanged.

This revision of [Hexagon 2612.04348v3](https://hexagonmath.org/2612.04348v3) restates the problem, running time and comparison with prior work in the abstract. The mathematical results and proof code are unchanged.

The previous revision was based on [Hexagon 2612.04348v2](https://hexagonmath.org/2612.04348v2). Added the four-column example to the abstract. Stated the full-row-rank and weight assumptions, compared word RAM instructions with the Las Vegas arithmetic bound, and linked the execution proof at word-ram-v1. The main theorem and Lean proof are unchanged.

[v1](https://hexagonmath.org/2612.04348v1) → [v2](https://hexagonmath.org/2612.04348v2) · Version 2 reorganized the exposition and added a guide to the Lean correspondence and replay in Appendix A.

## Building this edition

The manuscript is a self-contained pdfLaTeX file. Run pdfLaTeX from the paper directory until references stabilize.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
```

## Preparation and attribution

The proof development used AI assistance. OpenAI ChatGPT drafted the original exposition and Japanese translation from the public word-ram-v1 release. OpenAI Codex assisted with this editorial revision. The Lean 4 theorem WMI.deterministic_word_ram proves existence of a finite deterministic program, exact output or infeasibility, and the word and instruction bounds for each admissible input. The formal checks concern the modeled machine. The interpretation of the definitions and their correspondence to the paper require separate review.

The source article by Kazuki Matoya is available on [Hexagon](https://hexagonmath.org/2612.04348v2) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The editorial changes to the manuscript are listed above. The proof software and its dependencies retain their respective terms.
