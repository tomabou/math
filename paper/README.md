# A Deterministic Strongly Polynomial Algorithm for Weighted Linear Delta-Matroid Intersection

**Kazuki Matoya** · [Read the paper](paper.pdf) · [Source](paper.tex) · [Main theorem](../LDMI/Main.lean#L22) · [Verification record](../VERIFICATION.md)

The [source](paper.tex) is self-contained. The bibliography is inline and the diagram uses TikZ. With a standard TeX Live installation, run the following in this directory.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Alternatively, run `pdflatex -no-shell-escape -halt-on-error paper.tex` three times. The document does not require BibTeX or any network access.

Section 10.2 links to the proof inputs at commit [`4bf4af0f4c5c`](https://github.com/tomabou/WeightedLDMI/tree/4bf4af0f4c5ce31640b2c1701b77401517dd2573) of `tomabou/WeightedLDMI`. For exact reproduction, check the SHA-256 value of [the manifest](../PROOF-SHA256SUMS) against Section 10.2 and verify each listed path.
