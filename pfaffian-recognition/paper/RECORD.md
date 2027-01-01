# Finding Pfaffian Orientations in Polynomial Time

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon 2701.00570](https://hexagonmath.org/2701.00570) · Preprint of 1 January 2027 · [BibTeX](citation.bib) · [CITATION.cff](../CITATION.cff)

The first Hexagon version appeared under the title *Pfaffian Recognition is in P*.

| Edition | Manuscript | Single-file source | Abstract |
| --- | --- | --- | --- |
| English | [PDF, 4 pages](main.pdf) | [main.tex](main.tex) | [Plain text](abstract.txt) |
| 日本語 | [PDF、全4ページ](main-ja.pdf) | [main-ja.tex](main-ja.tex) | [テキスト](abstract-ja.txt) |

Both editions use the [Matoya series template](../../hexagon/template/) and share the same equation, theorem, citation and page numbers. Each source embeds the style and bibliography.

## Historical sources

[Kasteleyn (1963)](https://doi.org/10.1063/1.1703953) used Pfaffians for close-packed dimers on planar lattices. At unit weights this counts perfect matchings. His [1967 chapter](https://zbmath.org/3326387) is a standard source for the planar graph theorem. See also [Thomas, Theorem 1.1](https://thomas.math.gatech.edu/PAP/pfafsurv.pdf#page=2).

[Little (1973), Corollary 2, p. 763](https://doi.org/10.4153/CJM-1973-077-1) gives a parity obstruction. In a family of perfect matchings using every edge an even number of times, reversing any edge preserves the parity of the number of negative terms. The six perfect matchings of $K_{3,3}$ on page 1 illustrate the criterion. [Little (1974), p. 64](https://doi.org/10.1007/BFb0057377) describes the characterization of Pfaffian graphs as open.

[Vazirani and Yannakakis (1989), p. 180](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=2) explicitly call the complexity of recognition a long-standing open problem. [Theorem 3.1, p. 184](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=6) relates recognition to verification of a given orientation. An [earlier version](https://doi.org/10.1007/3-540-19488-6_149) appeared at ICALP 1988. Polynomial-time recognition for bipartite graphs is due independently to [Robertson, Seymour and Thomas](https://doi.org/10.2307/121059) and [McCuaig](https://doi.org/10.37236/1832). For general graphs, [Pant and Singh, Theorem 1.1 and Section 5](https://arxiv.org/abs/2610.29817v2) establish the randomized bound and ask about deterministic recognition.

## Result and dependencies

**Theorem 1.** For an explicitly given finite simple graph, a deterministic polynomial-time algorithm finds a Pfaffian orientation or concludes that none exists. The orientation convention uses equal signs for the terms of the perfect matchings. Every orientation qualifies if there is no perfect matching.

| Page | Argument | Source |
| --- | --- | --- |
| 1 | Signs, binary equations and the $K_{3,3}$ obstruction | [Pant and Singh, Lemma 2.1](https://arxiv.org/abs/2610.29817v2) · [Little, Corollary 2](https://doi.org/10.4153/CJM-1973-077-1) |
| 2 | Tutte matrix and Jacobi’s complementary minor identity | [Tutte (1947)](https://doi.org/10.1112/jlms/s1-22.2.107) · [Horn and Johnson, Matrix Analysis](https://doi.org/10.1017/CBO9781139020411) |
| 2 | The wrong-sign polynomial and its square formula | [Pant and Singh, Lemmas 2.3 and 3.4, Eq. (4)](https://arxiv.org/pdf/2610.29817v2#page=9) |
| 2 | Absorb the full edge weights to obtain degree two | [Equation (5)](main.pdf#page=2) · [Lean](../PfaffianRecognition/Response.lean#L47) |
| 3 | One regular base and one common center | [Matoya, Theorem 3, Algorithm 1 and Proposition 4](https://hexagonmath.org/pdf/2612.09187v3#page=6) |
| 3 | Extract a violated row and project onto the solution space | [Pant and Singh, Theorem 3.7](https://arxiv.org/abs/2610.29817v2) · [Equation (7)](main.pdf#page=3) |
| 4 | Bit bounds and verification | [Bounded coefficient rank, Sections 7.6 and 9](https://hexagonmath.org/2612.09187v3) · [determinant subroutine](../../determinant-sum-pit/PITDetCost.lean#L121) from [the fixed-sum project, Section 6.1](https://hexagonmath.org/2612.13433) |

The references to Pant and Singh use [arXiv v2](https://arxiv.org/abs/2610.29817v2). See also [ECCC TR26-337](https://eccc.weizmann.ac.il/report/2026/337/). Equation (4) incorporates the two auxiliary bits of equation (1). The common center theorem is used at block width two with target degrees one and two. The fixed number of determinants in the identity testing result is not a hypothesis of Theorem 1.

## Verification

[`Pfaffian.pfaffian_recognition_in_p`](../PfaffianRecognition/Main.lean#L120) establishes decision, construction, uniform generation and polynomial complexity bounds in the closed program model over the two-element field. The simulation on a tape machine is explained in Section 4. The proof chooses fixed finite test families existentially. It supplies no numerical exponent or practical solver.

The [source manifest](../docs/lean-sources.sha256) has SHA-256 `602649b80c04925e98768eb8a17f2c0e1fcf45d7149374ceaf83cb7acc38c4db`. To reproduce the proof with both sibling projects present, run the following from `pfaffian-recognition`.

~~~sh
bash scripts/verify.sh --cache --fresh
~~~

[Full verification details](../docs/Verification.md) · [論文と Lean の対応](../docs/Lean-map-ja.md) · [証明の要点](../docs/Proof-ja.md)

## Typesetting

Use pdfLaTeX with Latin Modern, AMS packages, mathtools, microtype, bookmark, hyperref, geometry, xcolor, fancyhdr, titlesec and etoolbox. The Japanese edition also needs CJKutf8, the Wadalab Japanese fonts and `wadalab.map`.

In the project directory, `bash scripts/check-paper.sh` tests the two submissions in separate temporary directories, each containing only the selected source as `main.tex`. It runs pdfLaTeX three times with shell escape disabled, checks the final log and compares the label and citation numbering. Use `bash scripts/check-paper.sh en` to check only the English source. To produce a PDF directly from this directory, run

~~~sh
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error main.tex || exit 1
done
~~~

日本語版のみを組版する場合は、上のコマンドで `main-ja.tex` を指定する。英語版のコンパイルには日本語フォントを必要としない。

## Methodology

OpenAI Codex (GPT-6) assisted with the reduction, proofs, Lean formalization, drafting, translation, typesetting and checks of references and builds.
