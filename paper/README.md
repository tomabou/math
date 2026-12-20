# Weighted Linear Delta-Matroid Intersection in Lean

**KazukiMatoya** · [Read the paper](paper.pdf) · [Source](paper.tex) · [Main theorem](../LDMI/Main.lean#L22) · [Verification record](../VERIFICATION.md)

The [source](paper.tex) is self-contained. The bibliography is inline and the diagram uses TikZ. With a standard TeX Live installation, run the following in this directory.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Alternatively, run `pdflatex -no-shell-escape -halt-on-error paper.tex` three times. The document does not require BibTeX or any network access.

The paper's links point to the default branch of [tomabou/WeightedLDMI](https://github.com/tomabou/WeightedLDMI). For exact reproduction, check the SHA-256 value of [the manifest](../PROOF-SHA256SUMS) against Section 10.2 and verify each listed path.
