# A Deterministic $O_\varepsilon(mn^{5/2+\varepsilon})$ Algorithm for Weighted Linear Matroid Parity

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon 2612.13268](https://hexagonmath.org/2612.13268) · [PDF](main.pdf) · [TeX](main.tex) · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [CFF](../CITATION.cff)

## What the theorem guarantees

| Question | Result |
|---|---|
| Input representation | A full-row-rank $m\times n$ matrix with $n/2$ prescribed column pairs. The arithmetic bound assumes $m>0$ |
| Field and weights | Any field with exact equality. Prices in a linearly ordered abelian group with a positive unit and exact halving. The word bound fixes a finite field $F$ and signed integer weights of magnitude at most $(n+2)^d$ for a fixed integer $d\ge0$ |
| Output | A minimum-weight basis made of whole pairs or infeasibility. The word bound includes zero rows with the empty answer |
| Randomness and guarantee | Deterministic for fixed $\varepsilon>0$ |
| Cost model | Exact arithmetic RAM or a scalar RAM with logarithmic words |
| Worst-case work | $O_\varepsilon(mn^{5/2+\varepsilon})$ arithmetic RAM instructions (Theorem 1.1). $O_{F,d,\varepsilon}(\max(1,m)\max(1,n)^{5/2+\varepsilon})$ word RAM instructions (Theorem 1.2) |
| Bit lengths and space | The arithmetic result gives no general bit bound over the rationals |

## How it relates to other results

[Linear matroid parity](https://hexagonmath.org/2612.04817) maximizes the number of independent pairs, even when no such set spans. Here an admissible choice must be a basis and minimizes total cost. [Graphic matroid parity](https://hexagonmath.org/2612.10384) uses endpoints and maximizes the number of edge pairs forming a forest.

[Compare the papers](../../hexagon/README.md) · [日本語で読む](../../hexagon/README.ja.md)

## From the paper to Lean

| Paper | Lean declaration | Toolchain |
|---|---|---|
| [Theorem 1.1](main.pdf#page=1) | [`WeightedLinearMatroidParity.timeBound`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-linear-matroid-parity/Lean/PortEpochWeightedParityMain.lean#L9) | [`leanprover/lean4:v4.34.1`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-linear-matroid-parity/lean-toolchain) |
| [Theorem 1.2](main.pdf#page=2) | [`WordAudit.Clock.Agenda.Send.High.Grid.deterministic_word_ram`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-linear-matroid-parity/word-ram/Lean/WordCPUMain.lean#L19) | [`leanprover/lean4:v4.34.1`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-linear-matroid-parity/word-ram/lean-toolchain) |

Both Lean projects use Lean 4.34.1. Each theorem proves the answer and an instruction bound for an execution of the specified machine. The programs use a block pivot, while the paper gives a local construction in child-first order. The independent-pair corollary, the flat RAM interpretation and the Python implementation are separate. See the [correspondence guide](../docs/LEAN-MAP.md).

See the [verification section](main.pdf#page=27) and [proof sources at `a9c74f3ff31b340994f0bbb70b8bc4939671ff82`](https://github.com/tomabou/math/tree/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-linear-matroid-parity). The commands below are for the specified snapshot. Check the [project instructions](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-linear-matroid-parity/README.md) for prerequisites, cache options and resource requirements.

Run in a new directory with Git, Lean and the project prerequisites installed. The replay may fetch dependencies and use substantial memory and disk space.

```sh
git clone https://github.com/tomabou/math.git proof-13268
cd proof-13268
git checkout --detach a9c74f3ff31b340994f0bbb70b8bc4939671ff82
cd weighted-linear-matroid-parity
bash scripts/check.sh both --sources
bash scripts/check.sh both --fresh
```

## Editorial history

This revision of [Hexagon 2612.13268v2](https://hexagonmath.org/2612.13268v2) restates the problem, running time and comparison with prior work in the abstract. The mathematical results and proof code are unchanged.

The previous revision was based on [Hexagon 2612.13268v1](https://hexagonmath.org/2612.13268v1). Opened the abstract with the four-pair example and compared the exponent with the field-operation bound of Iwata and Kobayashi. Updated the English and Japanese front matter and linked both formal machine statements. The main theorem and Lean proof are unchanged.

## Building this edition

The manuscript is a self-contained pdfLaTeX file. The [Japanese edition](main-ja.pdf) uses LuaLaTeX. See the [build instructions](README.md). Run pdfLaTeX from the paper directory until references stabilize.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
```

## Preparation and attribution

The original arithmetic algorithm and Lean proof were developed with AI assistance. OpenAI Codex helped examine the two formal developments and related literature, prepare and check the mathematical arguments, draft the English and Japanese texts, run the example checks and revise the abstracts. The two Lean results concern the specified arithmetic and word machines. The paper discusses the differences between their constructions and the exposition. This editorial revision did not repeat the Lean builds.

The source article by Kazuki Matoya is available on [Hexagon](https://hexagonmath.org/2612.13268v1) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The editorial changes to the manuscript are listed above. The proof software and its dependencies retain their respective terms.
