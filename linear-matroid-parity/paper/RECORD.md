# Improved Deterministic Time Bounds for Linear Matroid Parity over Arbitrary Fields

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon 2612.04817](https://hexagonmath.org/2612.04817) · [PDF](paper.pdf) · [TeX](paper.tex) · [Abstract](abstract.txt) · [BibTeX](citation.bib) · [CFF](../CITATION.cff)

## What the theorem guarantees

| Question | Result |
|---|---|
| Input representation | A full-row-rank $r\times M$ matrix, $r\ge1$, with $M=2n$ paired columns |
| Field and weights | A fixed field $F$. Unweighted |
| Output | A largest collection of pairs whose columns are jointly independent |
| Randomness and guarantee | Deterministic for fixed $\varepsilon>0$ |
| Cost model | Exact unit-cost field arithmetic, equality tests and data access |
| Worst-case work | $O_{F,\varepsilon}(Mr^{3/2+\varepsilon}+M\sqrt r\log_2 n)$. For a fixed finite field with an enumeration (Theorem 1.2), $O_{F,\varepsilon}(Mr^{3/2+\varepsilon})$ for all widths |
| Bit lengths and space | The operation bounds do not give a bit or total workspace bound |

## How it relates to other results

[Graphic matroid parity](https://hexagonmath.org/2612.10384v1) exploits endpoint input to avoid a dense matrix. On $v$ vertices and $n$ edge pairs it takes $O(v+n\sqrt v\log(2v))$ unit-cost operations. The general linear result here accepts full-row-rank matrices of positive rank. On the binary incidence representation with one row removed per component, $M=2n$ and $r$ is the vertex count minus the number of components.

[Compare the papers](../../hexagon/README.md) · [日本語で読む](../../hexagon/README.ja.md)

## From the paper to Lean

| Paper | Lean declaration | Toolchain |
|---|---|---|
| [Theorem 1.1](paper.pdf#page=2) | [`UMP.any_field_core`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/linear-matroid-parity/UMP/UnitDeterministic.lean#L118) | [`leanprover/lean4:v4.34.1`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/linear-matroid-parity/lean-toolchain) |

Lean 4.34.1 and mathlib formalize the optimal mask and charge for one evaluation. Theorem 1.2 (`UMP.deterministic_unit_cost` in the same file) additionally assumes a fixed finite field with an enumeration. The arithmetic model includes exact tests, array accesses and control flow. Total workspace, rational bit complexity and floating-point stability fall outside these bounds.

See the [verification section](paper.pdf#page=42) and [proof sources at `c3d168765d78454c491ab5cd581886c3f1e038ca`](https://github.com/tomabou/math/tree/c3d168765d78454c491ab5cd581886c3f1e038ca/linear-matroid-parity). The commands below are for the specified snapshot. Check the [project instructions](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/linear-matroid-parity/README.md) for prerequisites, cache options and resource requirements.

Run in a new directory with Git, Lean and the project prerequisites installed. The replay may fetch dependencies and use substantial memory and disk space.

```sh
git clone https://github.com/tomabou/math.git proof-04817
cd proof-04817
git checkout --detach c3d168765d78454c491ab5cd581886c3f1e038ca
cd linear-matroid-parity
bash scripts/verify.sh
```

## Editorial history

The proof links and replay instructions now use the consolidated [tomabou/math](../../README.md) repository. The Lean source files are unchanged.

This revision of [Hexagon 2612.04817v2](https://hexagonmath.org/2612.04817v2) restates the problem, running time and comparison with prior work in the abstract. The mathematical results and proof code are unchanged.

The previous revision was based on [Hexagon 2612.04817v1](https://hexagonmath.org/2612.04817v1). Highlighted the failure of simultaneous disjoint exchanges in the abstract. Clarified how width and the field affect the bounds. Distinguished unweighted parity from weighted parity bases and linked the later endpoint algorithm for graphic inputs. The main theorem and Lean proof are unchanged.

## Building this edition

The manuscript is a self-contained pdfLaTeX file. Run pdfLaTeX from the paper directory until references stabilize.

```sh
pdflatex -no-shell-escape -halt-on-error paper.tex
```

## Preparation and attribution

AI tools assisted with mathematical arguments, Lean formalization, manuscript drafting and revision, and consistency checks. OpenAI Codex assisted with this editorial revision. The Lean 4 proofs establish optimality and operation bounds in the specified evaluation model. The rectangular multiplication argument uses the cited OpenAI tensor witness. The comparisons and exposition are separate from the formal claims.

The source article by Kazuki Matoya is available on [Hexagon](https://hexagonmath.org/2612.04817v1) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The editorial changes to the manuscript are listed above. The proof software and its dependencies retain their respective terms.
