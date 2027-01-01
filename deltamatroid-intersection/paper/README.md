# Fast Witness Recovery for Weighted Linear Delta-Matroid Intersection

**Kazuki Matoya** · Editorial revision prepared 31 December 2026

[Read the paper](main.pdf) · [Single-file pdfLaTeX source](main.tex) · [Abstract](abstract.txt) · [Guide to the proof](../docs/proof-map.md)

For a first reading, see the comparison with Koana and Wahlström in Table 1 and follow the same triangle from Figure 1 to Figure 2. Figure 3 explains which rows disappear in each recursive call. A rank test decides whether the root determinant is identically zero. Individual choices compare the orders of two $2\times 2$ determinants.

## Build from the source archive

From the project directory run

```sh
python3 scripts/build-paper.py
```

Python 3.10 or newer and a TeX distribution with pdfLaTeX are sufficient. A full TeX Live installation works. On Debian, the relevant package groups are `texlive-latex-extra`, `texlive-fonts-recommended`, `texlive-pictures` and `lmodern`. The optional `pdffonts` check uses `poppler-utils`.

The script creates `dist/hexagon-source.zip`, extracts **only** `main.tex` into an empty temporary directory, runs pdfLaTeX three times with shell escape disabled, and writes `dist/deltamatroid-intersection.pdf`. It checks for undefined references, line overflow and font substitution. TikZ supplies all three figures and the bibliography is inline. No BibTeX run, external illustrations, network access or Lean build is required.

- `--compare` checks byte equality with the tracked [PDF](main.pdf). Use the same TeX engine, fonts and package versions for this stronger check. The reference build used pdfTeX 3.141592653-2.6-1.40.26 from Debian 13.
- `--update` replaces the tracked PDF after a successful build.
- The minimal manual build is `pdflatex -halt-on-error -no-shell-escape main.tex` three times in this directory.

## Source deposit

The English manuscript revises [Hexagon 2612.09200v1](https://hexagonmath.org/2612.09200v1). Section 11 links to the public Lean project and identifies its proof inputs at commit [`c3d168765d78`](https://github.com/tomabou/math/tree/c3d168765d78454c491ab5cd581886c3f1e038ca/deltamatroid-intersection). The source ZIP contains `main.tex` at its root. Keep the Lean sources, companion programs, PDFs, Japanese reading guide, repository history and build logs outside that ZIP. See the [Japanese publication and revision notes](../docs/hexagon.ja.md) for version information and build checks.

The paper identifies the proof snapshot by the digest of [PROOF-SHA256SUMS](../PROOF-SHA256SUMS). The [verification record](../VERIFICATION.md) documents what that check covers.
