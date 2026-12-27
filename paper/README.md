# A Strongly Polynomial Las Vegas Algorithm for Weighted Linear Matroid Intersection over Arbitrary Fields

**Kazuki Matoya** · [PDF](main.pdf) · [LaTeX entry point](main.tex) · [Abstract](abstract.txt) · [Paper to Lean](../docs/paper-map.md) · [Formal theorem](../WLMI.lean)

## Read the paper

Table 1 on the first page compares running times, fields and weight assumptions. Theorem 1.1 states the three objectives and both arithmetic bounds. Theorem 1.2 adds polynomial intermediate bit length on every tape for rational data. [`WLMI.uniform_rational`](../WLMI.lean) proves both guarantees for one program. [Section 11](rational.tex) gives the argument, including the [polynomial-time binary simulation](binary.tex) on a multitape machine. [Section 12](audit.tex) describes the scope of the Lean verification. Section 1.4 explains the rank dependence and gives a page index. Figure 2 assembles the solver. The [formalization](../README.md) includes the components that construct the program and charge for its construction.

## Build

From the repository root, with Python 3.10+ and a full TeX Live distribution on the path, run

```sh
python3 paper/build.py
```

The script copies the referenced source files to a temporary directory, runs pdfLaTeX three times with shell escape disabled, checks the log and replaces `paper/main.pdf` on success. To create a new source archive as well, use

```sh
python3 paper/build.py --zip WLMI-v2-Hexagon.zip --single WLMI-v2.tex
```

The optional `--single` argument produces a self-contained TeX file, builds it in an empty folder and compares the two PDF text layouts when `pdftotext` is available. For submission choose either the ZIP with `main.tex` or the single file. All sources include the same inline references.

Alternatively, from this directory run `pdflatex -halt-on-error main.tex` until cross-references stabilize. The figures use TikZ and the bibliography is typeset from [refs.tex](refs.tex). No external figures, BibTeX, Python execution inside TeX or shell escape are required.

## Submission information

| Field | Value |
|---|---|
| Title | A Strongly Polynomial Las Vegas Algorithm for Weighted Linear Matroid Intersection over Arbitrary Fields |
| Author | Kazuki Matoya |
| Abstract | [Plain text with inline mathematics](abstract.txt) |
| Revision summary | [Changes from version 1](changes-v2.txt) |
| Suggested arXiv primary category | cs.DS, Data Structures and Algorithms |
| Possible related category | math.OC, Optimization and Control |
| Suggested MSC 2020 | 05B35, 90C27 |
| TeX engine and entry point | pdfLaTeX, `main.tex` |
| Keywords | Weighted matroid intersection, strongly polynomial algorithms, Las Vegas algorithms, matrix multiplication, Lean 4 |

The flat source ZIP contains only the 18 TeX files. The repository contains the PDF, proofs, audit and build tooling separately. See the [arXiv TeX requirements](https://info.arxiv.org/help/submit_tex.html), [arXiv authorship and AI guidance](https://info.arxiv.org/help/moderation/index.html) and [Hexagon deposit information](https://hexagonmath.org/about).

This revision is prepared as a successor to [Hexagon 2612.05444v1](https://hexagonmath.org/2612.05444v1). Before a deposit, confirm authorship, the contributor's ORCID where required, the source link in Section 12, the chosen distribution license and any declarations of AI assistance and human review. The manuscript includes an AI-use statement. The author is responsible for checking the manuscript, its citations and how the formal model matches the intended claim. The files do not record a version 2 submission.
