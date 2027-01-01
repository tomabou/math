# Weighted Linear Delta-Matroid Intersection in Deterministic $O_\varepsilon(N^{5/2+\varepsilon}\log(2+W))$ Time

**[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X)** · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [Lean theorem](../FastLDMI/Main.lean#L54) · [Verification](../VERIFICATION.md)

| Edition | Paper | Standalone source | Engine |
|---|---|---|---|
| English | [PDF, 209 pages](main.pdf) | [main.tex](main.tex) | pdfLaTeX |

Theorem 1.1 on page 1 gives the guarantee. Section 2 on page 3 explains why two individually valid exchanges can fail together and how the algorithm processes one weight digit. Section 21 on page 199 assembles the algorithm and proves the bound. Section 21.3 on page 201 identifies the Lean theorem. Appendix A supplies the matrix multiplication argument used in Section 5.

## Finding a proof

| Topic | Paper | Lean project |
|---|---|---|
| Inputs, witnesses and operation bound | Theorem 1.1 | [Main theorem](../FastLDMI/Main.lean#L54) · [Corollaries](../FastLDMI/Statement.lean) |
| Reduction and representation | Section 3 | [Skew matrices](../FastLDMI/SkewInput.lean) · [Earlier results](../docs/MATOYA.md) |
| Arithmetic and matrix algorithms | Section 5 and Appendix A | [Field operations](../docs/Field.md) · [Matrix multiplication](../FastLDMI/MM/README.md) |
| Search and integer scaling | Sections 6–8 | [Search steps](../docs/SearchSteps.md) · [Digits](../docs/DigitSteps.md) |
| How the execution determines the cost | Section 21 | [Execution](../docs/Execution.md) · [Cost model](../docs/Metering.md) |

英語論文は1ページに主定理、3ページからアルゴリズムの考え方、199ページから主定理の証明を掲載しています。201ページの第21.3節に Lean の主定理との対応があります。[日本語の証明案内](../docs/README.ja.md)から各ファイルをたどれます。

## Typesetting

Run the following command three times in this directory. The figures, bibliography and series style are included in the source.

~~~sh
pdflatex -no-shell-escape -halt-on-error main.tex
~~~
