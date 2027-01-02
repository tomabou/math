# Combinatorial optimization and symbolic matrices

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [日本語](README.ja.md) · [Reading guide](hexagon/README.md) · [Assumptions and bounds](hexagon/bounds.md) · [BibTeX](hexagon/matoya.bib) · [LaTeX template](hexagon/template/README.md)

![The two perfect matchings of a bipartite six-cycle give the terms acf and bde in the determinant.](hexagon/assets/matching.svg)

**How does a graph problem become a matrix problem?** In the example above, each perfect matching selects one entry per row and column. The two products, $acf$ and $bde$, are exactly the two nonzero terms of the determinant.

Start with [weighted bipartite matching](weighted-bipartite-matching/paper/main.pdf) for the graph problem, or [symbolic rank](edmonds-2r/paper/main.pdf) for the matrix perspective. The [reading guide](hexagon/README.md) compares the guarantees and computational models.

This repository contains 20 papers by [Kazuki Matoya](https://hexagonmath.org/users/user_e73cc5d0-fd2b-4a93-9838-c080080ac94e), each with a Lean 4 formalization. Select a project for its overview or a paper number for its Hexagon version history. PDF and TeX links open the repository editions.

## Weighted matching and matroid intersection

| ID | Project | Paper | Lean 4 |
|---|---|---|---|
| [2612.05948](https://hexagonmath.org/2612.05948) | [Strongly polynomial weighted bipartite matching](weighted-bipartite-matching/) | [PDF](weighted-bipartite-matching/paper/main.pdf) · [TeX](weighted-bipartite-matching/paper/main.tex) · [Record](weighted-bipartite-matching/paper/RECORD.md) | [Guide](weighted-bipartite-matching/verification/README.md) |
| [2612.06996](https://hexagonmath.org/2612.06996) | [Weighted bipartite matching by binary isolation](weighted-bipartite-matching-near-linear/) | [PDF](weighted-bipartite-matching-near-linear/paper/main.pdf) · [TeX](weighted-bipartite-matching-near-linear/paper/main.tex) · [Record](weighted-bipartite-matching-near-linear/paper/RECORD.md) | [Guide](weighted-bipartite-matching-near-linear/verification/near/README.md) |
| [2612.09194](https://hexagonmath.org/2612.09194) | [Weighted matching in general graphs](weighted-matching/) | [PDF](weighted-matching/paper/main.pdf) · [TeX](weighted-matching/paper/main.tex) · [Record](weighted-matching/paper/RECORD.md) · [日本語](weighted-matching/paper/main-ja.pdf) | [Guide](weighted-matching/docs/proof-map.md) |
| [2612.04348](https://hexagonmath.org/2612.04348) | [Weighted linear matroid intersection on a word RAM](weighted-linear-matroid-intersection/) | [PDF](weighted-linear-matroid-intersection/paper/main.pdf) · [TeX](weighted-linear-matroid-intersection/paper/main.tex) · [Record](weighted-linear-matroid-intersection/paper/RECORD.md) | [Guide](weighted-linear-matroid-intersection/docs/audit.md) |
| [2612.05444](https://hexagonmath.org/2612.05444) | [Las Vegas weighted linear matroid intersection](weighted-linear-matroid-intersection-nr32/) | [PDF](weighted-linear-matroid-intersection-nr32/paper/main.pdf) · [TeX](weighted-linear-matroid-intersection-nr32/paper/main.tex) · [Record](weighted-linear-matroid-intersection-nr32/paper/RECORD.md) | [Guide](weighted-linear-matroid-intersection-nr32/docs/audit.md) |
| [2612.04675](https://hexagonmath.org/2612.04675) | [Deterministic weighted linear delta-matroid intersection](weighted-linear-delta-matroid-intersection/) | [PDF](weighted-linear-delta-matroid-intersection/paper/paper.pdf) · [TeX](weighted-linear-delta-matroid-intersection/paper/paper.tex) · [Record](weighted-linear-delta-matroid-intersection/paper/RECORD.md) | [Guide](weighted-linear-delta-matroid-intersection/VERIFICATION.md) |
| [2612.09200](https://hexagonmath.org/2612.09200) | [Randomized witness recovery for linear delta-matroid intersection](deltamatroid-intersection/) | [PDF](deltamatroid-intersection/paper/main.pdf) · [TeX](deltamatroid-intersection/paper/main.tex) · [Record](deltamatroid-intersection/paper/RECORD.md) | [Guide](deltamatroid-intersection/VERIFICATION.md) |
| [2701.00775](https://hexagonmath.org/2701.00775) | [Weighted linear delta-matroid intersection by scaling](weighted-linear-delta-matroid-intersection-scaling/) | [PDF](weighted-linear-delta-matroid-intersection-scaling/paper/main.pdf) · [TeX](weighted-linear-delta-matroid-intersection-scaling/paper/main.tex) · [Paper guide](weighted-linear-delta-matroid-intersection-scaling/paper/README.md) | [Guide](weighted-linear-delta-matroid-intersection-scaling/VERIFICATION.md) |
| [2701.00570](https://hexagonmath.org/2701.00570) | [Finding Pfaffian Orientations in Polynomial Time](pfaffian-recognition/) | [PDF](pfaffian-recognition/paper/main.pdf) · [TeX](pfaffian-recognition/paper/main.tex) · [Record](pfaffian-recognition/paper/RECORD.md) · [日本語](pfaffian-recognition/paper/main-ja.pdf) | [Guide](pfaffian-recognition/docs/Verification.md) |

## Directed graphs

| ID | Project | Paper | Lean 4 |
|---|---|---|---|
| [2701.01213](https://hexagonmath.org/2701.01213) | [Shortest even directed cycle](shortest-even-directed-cycle/) | [PDF](shortest-even-directed-cycle/paper/main.pdf) · [TeX](shortest-even-directed-cycle/paper/main.tex) · [Notes](shortest-even-directed-cycle/paper/README.md) · [日本語](shortest-even-directed-cycle/paper/main-ja.pdf) | [Guide](shortest-even-directed-cycle/docs/Verification.md) |

## Matroid parity

| ID | Project | Paper | Lean 4 |
|---|---|---|---|
| [2612.04817](https://hexagonmath.org/2612.04817) | [Linear matroid parity over arbitrary fields](linear-matroid-parity/) | [PDF](linear-matroid-parity/paper/paper.pdf) · [TeX](linear-matroid-parity/paper/paper.tex) · [Record](linear-matroid-parity/paper/RECORD.md) | [Guide](linear-matroid-parity/VERIFICATION.md) |
| [2612.10384](https://hexagonmath.org/2612.10384) | [Graphic matroid parity](graphic-matroid-parity/) | [PDF](graphic-matroid-parity/paper/paper.pdf) · [TeX](graphic-matroid-parity/paper/paper.tex) · [Record](graphic-matroid-parity/paper/RECORD.md) | [Guide](graphic-matroid-parity/VERIFICATION.md) |
| [2612.13268](https://hexagonmath.org/2612.13268) | [Minimum-weight bases of column pairs](weighted-linear-matroid-parity/) | [PDF](weighted-linear-matroid-parity/paper/main.pdf) · [TeX](weighted-linear-matroid-parity/paper/main.tex) · [Record](weighted-linear-matroid-parity/paper/RECORD.md) · [日本語](weighted-linear-matroid-parity/paper/main-ja.pdf) | [Guide](weighted-linear-matroid-parity/docs/VERIFICATION.md) |
| [2701.00763](https://hexagonmath.org/2701.00763) | [Maximum-weight independent sets of column pairs](weighted-linear-matroid-parity-nr53/) | [PDF](weighted-linear-matroid-parity-nr53/paper/main.pdf) · [TeX](weighted-linear-matroid-parity-nr53/paper/main.tex) · [Notes](weighted-linear-matroid-parity-nr53/paper/README.md) · [日本語](weighted-linear-matroid-parity-nr53/paper/main-ja.pdf) | [Guide](weighted-linear-matroid-parity-nr53/VERIFICATION.md) |
| NR15 | [Weighted linear matroid parity with row exponent $3/2+\varepsilon$](weighted-linear-matroid-parity-nr15/) | [PDF](weighted-linear-matroid-parity-nr15/paper/main.pdf) · [TeX](weighted-linear-matroid-parity-nr15/paper/main.tex) · [Notes](weighted-linear-matroid-parity-nr15/paper/README.md) · [日本語](weighted-linear-matroid-parity-nr15/paper/main-ja.pdf) | [Guide](weighted-linear-matroid-parity-nr15/VERIFICATION.md) |

## Symbolic rank and determinants

| ID | Project | Paper | Lean 4 |
|---|---|---|---|
| [2612.09001](https://hexagonmath.org/2612.09001) | [Symbolic rank with coefficient ranks at most two](edmonds-2r/) | [PDF](edmonds-2r/paper/main.pdf) · [TeX](edmonds-2r/paper/main.tex) · [Record](edmonds-2r/paper/RECORD.md) | [Guide](edmonds-2r/lean/README.md) |
| [2612.09187](https://hexagonmath.org/2612.09187) | [Symbolic rank with bounded coefficient ranks](edmonds-coefficient-rank/) | [PDF](edmonds-coefficient-rank/paper/main.pdf) · [TeX](edmonds-coefficient-rank/paper/main.tex) · [Record](edmonds-coefficient-rank/paper/RECORD.md) · [日本語・v2](edmonds-coefficient-rank/paper/main-ja.pdf) | [Guide](edmonds-coefficient-rank/docs/Verification.md) |
| [2612.10471](https://hexagonmath.org/2612.10471) | [Weighted Edmonds' problem](weighted-edmonds/) | [PDF](weighted-edmonds/paper/main.pdf) · [TeX](weighted-edmonds/paper/main.tex) · [Record](weighted-edmonds/paper/RECORD.md) | [Guide](weighted-edmonds/docs/Verification.md) |
| [2612.12918](https://hexagonmath.org/2612.12918) | [Subcubic symbolic rank for factored rank-two coefficients](rank2-edmonds/) | [PDF](rank2-edmonds/paper/main.pdf) · [TeX](rank2-edmonds/paper/main.tex) · [Record](rank2-edmonds/paper/RECORD.md) | [Guide](rank2-edmonds/VERIFY.md) |
| [2612.13433](https://hexagonmath.org/2612.13433) | [Identity testing for fixed sums of determinants](determinant-sum-pit/) | [PDF](determinant-sum-pit/paper/main.pdf) · [TeX](determinant-sum-pit/paper/main.tex) · [Record](determinant-sum-pit/paper/RECORD.md) · [日本語](determinant-sum-pit/paper/main-ja.pdf) | [Guide](determinant-sum-pit/docs/Verification.md) |

## Checking a proof

Open the Lean guide for the paper you want to check. Each project pins its own toolchain and dependencies. From the repository root, enter the project directory before running its commands. For 09001 the Lake project is in `edmonds-2r/lean/`.

For example, 13268 has separate arithmetic RAM and word RAM proofs. Check the files for both offline with Bash and GNU coreutils.

```sh
cd weighted-linear-matroid-parity
bash scripts/check.sh both --sources
```

This checks file hashes only. To build and replay both proofs, follow the [setup instructions](weighted-linear-matroid-parity/docs/VERIFICATION.md) and run `bash scripts/check.sh both --fresh` in the same directory. The first build may download Lean and its dependencies.

## Citation and provenance

Cite the paper version and the commit used to check its proof. See the [BibTeX entries](hexagon/matoya.bib) and the record for each paper. The [migration table](MIGRATION.md) maps the former repositories to their current directories. Each project retains its own licensing and attribution terms.
