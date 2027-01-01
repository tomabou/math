# A Deterministic $\widetilde O_{F,\varepsilon}(nr^{5/3+\varepsilon}\log(W+2))$ Algorithm for Weighted Linear Matroid Parity

**[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X)** · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [Lean theorem](../NR53/Main.lean#L32) · [Verification](../VERIFICATION.md)

| Edition | Paper | Standalone source | Engine |
|---|---|---|---|
| English | [PDF, 393 pages](main.pdf) | [main.tex](main.tex) | pdfLaTeX |
| 日本語 | [PDF、387ページ](main-ja.pdf) | [main-ja.tex](main-ja.tex) | LuaLaTeX |

In both editions, the main theorem is on page 3, the pseudocode on page 12 and the proof dependencies on page 16. The proof of the main bound begins on page 66 in English and page 69 in Japanese. Appendices A–M are part of the proof. Section 6.3 explains how to check the corresponding Lean statement.

## Finding a proof

Open [Lean-index.html](Lean-index.html) locally after downloading the project folder. This bilingual index connects individual headings with selected Lean declarations and both standalone sources. GitHub also displays [Lean references](lean-refs.tsv), [paper labels](paper-labels.tsv) and [terms](terms.tsv) as tables. The numbers in the TeX columns refer to the files in this folder.

日英とも3ページに主定理、12ページに疑似コード、16ページに証明をたどる順序があります。主定理の上界の証明は英語版66ページ、日本語版69ページからです。付録 A〜M も証明の一部です。第6.3節では形式証明と対応させて読む方法を示します。フォルダを取得し、[日英検索](Lean-index.html#ja) をローカルで開くと、節や用語から対応する Lean 宣言を検索できます。

Both PDFs link to the [Lean sources at cb518560cf39](https://github.com/tomabou/math/tree/cb518560cf3931b19baabdc307563e84492b56a8/weighted-linear-matroid-parity-nr53). The proof inputs in this directory match that revision.

## Typesetting

From this folder, run the command for the desired edition three times. Use TeX Live with AMS, TikZ, titlesec, etoolbox and hyperref, plus Latin Modern and microtype for English or LuaTeX-ja and Harano Aji fonts for Japanese. The figures and references are included in each source. For a separate build, copy just the desired source to an empty working directory first.

~~~sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
lualatex -no-shell-escape -interaction=nonstopmode -halt-on-error main-ja.tex
~~~

[The earlier paper](https://hexagonmath.org/abs/2612.13268v3) is a separate work with a different time bound. Its identifier belongs only to that paper.
