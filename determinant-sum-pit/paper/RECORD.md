# Deterministic Identity Testing for Fixed Sums of Determinants with Bounded Coefficient Rank

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · Revision of [Hexagon 2612.13433v1](https://hexagonmath.org/2612.13433v1) · 1 January 2027 · [BibTeX](citation.bib) · [CITATION.cff](../CITATION.cff)

| Edition | Manuscript | Single-file source | Abstract |
| --- | --- | --- | --- |
| English | [PDF, 19 pages](main.pdf) | [main.tex](main.tex) | [Text](abstract.txt) |
| 日本語 | [PDF、全21ページ](main-ja.pdf) | [main-ja.tex](main-ja.tex) | [テキスト](abstract-ja.txt) |

The two editions have the same theorem, equation and reference numbers. The manuscripts use the [Matoya series layout](../../hexagon/template/) with the common style embedded. Each contains the full mathematical proof, the vector figure and the bibliography. The proof of the common center theorem is in Appendix A.

## Result and scope

| Item | Guarantee |
| --- | --- |
| Input | Explicit square affine pencils over an arbitrary field in $n$ common commuting variables. Their orders may differ and are bounded by $m$. The weights and constant matrices are arbitrary. |
| Fixed parameters | The number $s$ of determinants and the rank bound $d$ on each variable coefficient matrix. |
| Output | $1$ if the weighted sum vanishes in the polynomial ring, $0$ otherwise. |
| Working field | The arbitrary-field algorithm simulates $K(t)$ with coefficient arrays over $K$. The rational algorithm works directly over $\mathbb Q$. |
| Time | Deterministic polynomial time in $m+n$ for fixed $s,d$. The model charges for scalar operations, zero tests, index operations, control and single-cell array accesses. |
| Sizes | For input rationals of at most $H$ bits each, intermediate bit lengths are polynomial in $m+n+H$. This includes the unreduced integer pairs and gcd remainders. |
| Parameter dependence | The finite test families, search depths and exponents may depend on $s,d$. The algorithm uses the pencil entries to choose its evaluation points. |

The zero matrix and the permutation matrix of an $n$-cycle agree on every proper principal minor and differ on the full determinant. Their generating polynomials agree whenever any coordinate is zero. Moving the center makes a single-coordinate change informative. See [Figure 1](main.pdf#page=3) and the [column calculation](main.pdf#page=7). The proof combines an evaluation version of [rank concentration](https://arxiv.org/abs/1309.5668v1) with [Matoya's common center theorem](https://hexagonmath.org/pdf/2612.09187v2#page=6). The [two-term rank-one case](https://arxiv.org/abs/2410.01961v1) follows from principal minor equivalence. The paper also derives a basis algorithm for linear relations among a fixed number of principal-minor vectors.

## From the paper to Lean

[Theorem 1.1](main.pdf#page=1) corresponds to [`BoundedRank.fixed_sum_pit`](../DetSumPIT.lean#L48-L93). The [public proof revision](https://github.com/tomabou/math/blob/03a08dc173b9beb14ae26e0dd7b71c84de6d29e5/determinant-sum-pit/DetSumPIT.lean#L48-L93) identifies the Lean sources independently of later manuscript revisions. The proof uses [Lean 4.28.0](../lean-toolchain) and the [pinned Lake dependencies](../lake-manifest.json). The formal theorem derives the answer and cost bounds from the same run, including initialization, simulation over the input field and the rational bit bound. The preparation of the finite test data by enumeration, the sharpness example and the procedure outputting a basis in Corollary 6.1 are proved in the paper separately.

[Verification in the paper](main.pdf#page=18) · [形式検証の範囲](main-ja.pdf#page=20) · [論文と Lean の対応](../docs/Lean-map-ja.md) · [Verification commands](../docs/Verification.md) · [Source checksums](../docs/lean-sources.sha256)

With the sibling [edmonds-coefficient-rank](../../edmonds-coefficient-rank/) directory present, run the following from the repository root.

~~~sh
cd determinant-sum-pit
bash scripts/verify.sh --cache
~~~

The checksum list covers the exact sources used here, including the sibling's root Lean files. Its SHA-256 is `1be94351207a1d6adc5bce6fd9a8bfc32504bbcb1ca49e195823b1bf901126ea`.

## Building the papers

From this directory, use a TeX Live installation with pdfLaTeX, Latin Modern, AMS packages, PGF/TikZ, microtype, booktabs, enumitem, needspace, bookmark and the series template packages. The Japanese edition also uses CJKutf8, Wadalab Mincho and Gothic fonts, and `wadalab.map`.

~~~sh
for source in main.tex main-ja.tex; do
  for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error "$source" || exit 1
  done
done
~~~

For a single-file submission, use the source of the chosen language as `main.tex` in its own directory. Both files have been tested independently in that form with shell escape disabled. They require no local style, image or bibliography files.

## Preparation and attribution

OpenAI Codex (GPT-6) assisted with proof development, Lean formalization, literature checks, drafting, revision, Japanese translation and typesetting. The common center argument and the single-pencil subroutine adapt [Kazuki Matoya, Hexagon 2612.09187v2](https://hexagonmath.org/2612.09187v2), distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proof has been reorganized to describe the finite tests, grid and bounds used for the sum of determinants.
