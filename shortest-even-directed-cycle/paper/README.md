# A Deterministic Polynomial-Time Algorithm for the Shortest Even Directed Cycle

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · Preprint of 1 January 2027

[Paper](main.pdf) · [Single-file TeX](main.tex) · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [日本語論文](main-ja.pdf) · [日本語 TeX](main-ja.tex) · [和文要旨](abstract-ja.txt) · [図解](guide-ja.pdf) · [図解の TeX](guide-ja.tex)

The input is a finite directed graph. The output marks precisely the arcs of one shortest even simple directed cycle, or is empty if no such cycle exists. The [Lean theorem](../SEDC.lean) bounds the number of elementary operations and the bit lengths of numerical arguments and results in the same execution. The [proof map](../docs/Lean-map.md) traces the construction back from that theorem.

## Where to find the arguments

The full English and Japanese papers have the same section, theorem and equation numbers. Page numbers in the table are the start pages in each PDF and link to the corresponding TeX lines. The shorter illustrated guide gives one page per section.

| English | 日本語論文 | 図解 | Subject | Source in the proof |
|---:|---:|---:|---|---|
| [1](main.tex#L156) | [1](main-ja.tex#L169) | [1](guide-ja.tex#L55) | Problem and theorem | [SEDC](../SEDC.lean), [GraphSequence](../SEDC/GraphSequence.lean) |
| [3](main.tex#L279) | [3](main-ja.tex#L237) | [2](guide-ja.tex#L104) | Odd permutations and the minimum weight | [Parity](../SEDC/Parity.lean), [Valuation](../SEDC/Valuation.lean) |
| [4](main.tex#L366) | [4](main-ja.tex#L290) | [3](guide-ja.tex#L142) | One small matrix for the marked minors | [Chart](../SEDC/Chart.lean), [Restriction](../SEDC/Restriction.lean), [Translated](../SEDC/Translated.lean) |
| [6](main.tex#L533) | [6](main-ja.tex#L384) | [4](guide-ja.tex#L177) | Regularity of the stored table | [Equations](../SEDC/Equations.lean), [ExactLift](../SEDC/ExactLift.lean) |
| [8](main.tex#L683) | [9](main-ja.tex#L521) | [5](guide-ja.tex#L205) | The first numerical center | [Frame](../SEDC/Frame.lean), [Initial](../SEDC/Initial.lean), [InitialCostStart](../SEDC/InitialCostStart.lean) |
| [9](main.tex#L787) | [10](main-ja.tex#L621) | [6](guide-ja.tex#L228) | Application of the common-center search | [Presentation](../SEDC/Presentation.lean), [Search](../SEDC/Search.lean) |
| [12](main.tex#L972) | [13](main-ja.tex#L780) | [7](guide-ja.tex#L257) | Scaling and recovery of a cycle | [Solver](../SEDC/Solver.lean), [Algorithm](../SEDC/Algorithm.lean), [GraphRecovery](../SEDC/GraphRecovery.lean) |
| [14](main.tex#L1127) | [16](main-ja.tex#L903) | [8](guide-ja.tex#L290) | Cost and intermediate bit lengths | [ComputeBound](../SEDC/ComputeBound.lean), [GraphSimulation](../SEDC/GraphSimulation.lean), [GraphAlgorithm](../SEDC/GraphAlgorithm.lean) |
| [16](main.tex#L1268) | [18](main-ja.tex#L993) | [9](guide-ja.tex#L321) | Formal statement and reproducibility | [Audit](../checks/Audit.lean), [Verification](../docs/Verification.md) |

## Source editions

Each paper is a single TeX file with its layout and bibliography included. Compile with pdfLaTeX three times, with shell escape disabled. Both use pict2e for the four-vertex example on page 2. The Japanese edition requires CJKutf8 and Wadalab Japanese fonts. The illustrated guide uses XeLaTeX and Noto CJK JP fonts. Run the following commands from this directory.

~~~sh
bash ../scripts/build-paper.sh
bash ../scripts/build-paper-ja.sh
bash ../scripts/build-guide.sh
~~~

The citation describes an unpublished manuscript. The proof uses [weighted-edmonds](../../weighted-edmonds/) at the [pinned source revision](https://github.com/tomabou/math/tree/927464a6a824f3e530491500d80ec5b12be2a3e4/weighted-edmonds).
