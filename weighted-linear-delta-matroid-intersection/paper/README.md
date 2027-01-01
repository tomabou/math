# A Deterministic Strongly Polynomial Algorithm for Weighted Linear Delta-Matroid Intersection

**Kazuki Matoya** · [Read the paper](paper.pdf) · [Source](paper.tex) · [Main theorem](../LDMI/Main.lean#L22) · [Verification record](../VERIFICATION.md)

The [source](paper.tex) is self-contained. The bibliography is inline and the diagram uses TikZ. With a standard TeX Live installation, run the following in this directory.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Alternatively, run `pdflatex -no-shell-escape -halt-on-error paper.tex` three times. The document does not require BibTeX or any network access.

Section 10.2 links to the proof inputs at commit [`c3d168765d78`](https://github.com/tomabou/math/tree/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-delta-matroid-intersection) of `tomabou/math/weighted-linear-delta-matroid-intersection`. For exact reproduction, check the SHA-256 value of [the manifest](../PROOF-SHA256SUMS) against Section 10.2 and verify each listed path.
