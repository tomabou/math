# Weighted Linear Matroid Parity in Deterministic $\widetilde{O}_{\varepsilon}(nr^{3/2+\varepsilon}\log(2+W))$ Time

**[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X)** · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [Lean theorem](../Elementary15.lean#L21) · [Verification](../VERIFICATION.md)

| Edition | Paper | Standalone source | Engine |
|---|---|---|---|
| English | [PDF, 184 pages](main.pdf) | [main.tex](main.tex) | pdfLaTeX |
| 日本語 | [PDF、170ページ](main-ja.pdf) | [main-ja.tex](main-ja.tex) · [概要](abstract-ja.txt) | pdfLaTeX |

Theorem 1.1 gives the bound. Section 1.2 compares it with the [earlier scaling algorithm](https://hexagonmath.org/abs/2701.00763v1). The idea of using the weighted solver recursively to construct local response bases arose first in the author's work on [weighted linear delta-matroid intersection](https://hexagonmath.org/abs/2701.00775v1). Section 13 adapts that idea to a single digit. The proof fixes the number of levels before receiving the input.

## Finding a proof

| Topic | English page | 日本語ページ | Source |
|---|---:|---:|---|
| Main theorem | 1 | 1 | [Statement in Lean](../Elementary15.lean#L21) |
| Earlier work and recursion | 3 | 3 | [English](main.tex#L248) · [日本語](main-ja.tex#L254) |
| Why simultaneous exchanges can fail | 4 | 4 | [English](main.tex#L378) · [日本語](main-ja.tex#L358) |
| Recursive construction of response bases | 85 | 78 | [English](main.tex#L6461) · [日本語](main-ja.tex#L5168) |
| One digit in execution order | 179 | 165 | [Composition](../NR15/Route/Build.lean) |
| Exponent improvement | 180 | 166 | [Exponents](../NR15/Cost/Exponent.lean) · [Iteration](../NR15/Boot/Reduce.lean) |
| Formal verification | 182 | 168 | [Checks](../VERIFICATION.md) · [日本語](../VERIFICATION15.ja.md) |

[Paper labels](paper-labels.tsv) lists the pages and source lines for each label. For a local view of the formal dependencies, download the project and open [proof-index15.html](../proof-index15.html). The paper derives field-independent constants. The Lean theorem chooses the program and constants after fixing the field.

両版とも主定理は1ページ、従来の上界と再帰の着想は3ページ、交換の相殺例は4ページです。[英日対照表](paper-labels.tsv)で番号、ページ、TeX の行番号を照合できます。論文で示した体に関する一様性と、体を固定する Lean の主張の違いは巻末に記しました。

## Typesetting

In a working copy, run pdfLaTeX three times per source to settle cross-references. All diagrams, style definitions and bibliography entries are included. The Japanese edition uses the TeX Live packages cjk and wadalab.

~~~sh
for file in main.tex main-ja.tex; do
  for pass in 1 2 3; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$file" || exit 1
  done
done
~~~

配布物の照合には元の PDF が必要です。組版するときは、両方の TeX ファイルを別の作業場所にコピーしてから上記のコマンドを実行してください。
