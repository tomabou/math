# A deterministic $\widetilde O_{F,\varepsilon}(nr^{5/3+\varepsilon}\log(W+2))$ algorithm for weighted linear matroid parity

**[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X)** · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [Lean theorem](../NR53/Main.lean#L32) · [Verification](../VERIFICATION.md)

| Edition | Paper | Standalone source | Engine |
|---|---|---|---|
| English | [PDF, 409 pages](main.pdf) | [main.tex](main.tex) | pdfLaTeX |
| 日本語 | [PDF、392ページ](main-ja.pdf) | [main-ja.tex](main-ja.tex) | LuaLaTeX |

For both versions, start on page 7 for the theorem, 12 for the pseudocode, 16 for the proof dependencies or 70 for the proof of the main theorem. Appendices A–M are part of the proof. Section 6.3 explains how to check the corresponding Lean statement.

## Finding a proof

Open [Lean-index.html](Lean-index.html) locally after downloading the project folder. This bilingual index connects individual headings with selected Lean declarations and both standalone sources. GitHub also displays [Lean references](lean-refs.tsv), [paper labels](paper-labels.tsv) and [terms](terms.tsv) as tables. The numbers in the TeX columns refer to the files in this folder.

日英とも7ページに主定理、12ページに疑似コード、16ページに証明をたどる順序、70ページに主定理の証明があります。付録 A〜M も証明の一部です。第6.3節では形式証明と対応させて読む方法を示します。フォルダを取得し、[日英検索](Lean-index.html#ja) をローカルで開くと、節や用語から対応する Lean 宣言を検索できます。

## Typesetting

From this folder, run the command for the desired edition three times. Use TeX Live with AMS, TikZ and hyperref, plus Latin Modern and microtype for English or LuaTeX-ja and Harano Aji fonts for Japanese. The figures and references are included in each source. For a separate build, copy just the desired source to an empty working directory first.

~~~sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
lualatex -no-shell-escape -interaction=nonstopmode -halt-on-error main-ja.tex
~~~

[The earlier paper](https://hexagonmath.org/abs/2612.13268v1) is a separate work with a different time bound. Its identifier belongs only to that paper.
