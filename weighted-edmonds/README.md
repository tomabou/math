# A Strongly Polynomial Algorithm for Weighted Edmonds' Problem with Bounded Coefficient Rank

**Kazuki Matoya** · [日本語](README.ja.md) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof guide](docs/Lean-map.md) · [Verification](docs/Verification.md)

[Hexagon 2612.10471](https://hexagonmath.org/2612.10471) · [Guarantees and revision history](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [Compare all 13 papers](https://github.com/tomabou/math/blob/main/hexagon/README.md)

The main Lean 4 theorem gives the weighted degree (Theorem 1.1). For a nonzero determinant, a [separate theorem](checks/Witness.lean#L358) also recovers a maximizing exponent and a short weight vector that makes it the unique maximizer (Theorem 14.1).

## The result

Let $C,A_1,\ldots,A_m$ be square matrices of order $n$ over an arbitrary field. Let $X_i$ be independent commuting variables and let the $w_i$ be signed integers. Compute the highest power of $t$ in

$$
\det\!\left(C+\sum_{i=1}^m X_i t^{w_i}A_i\right).
$$

The zero polynomial has a separate output. For instance, $\det\begin{pmatrix}X&X\\-X&X+Y\end{pmatrix}=2X^2+XY$. For weights $(3,-6)$ the answer is $6$ outside characteristic two and $-3$ in characteristic two.

[**WeightedEdmonds.strong_degree**](WeightedEdmonds.lean#L20) fixes only a bound $d$ on each $\operatorname{rank} A_i$. The constant matrix $C$ is unrestricted. There is a single deterministic program for all fields, dimensions and inputs at that bound.

* The result encodes either `none` or `some z`, where $z$ is the Laurent degree.
* The number of events is at most $(m+n+2)^{c_d}$, independent of the weights.
* Over the rationals every scalar in the output and in each event's argument and result has bit length at most $(L+2)^{b_d}$ for dense input length $L$.

The result and event list come from the same [execution](WeightedEdmonds/Model/Trace.lean). The [program syntax](WeightedEdmonds/Model/Syntax.lean) contains no instruction for assigning a cost. The theorem proves existence for each fixed $d$. Classical choices enter the proof. The project supplies neither a runnable solver for variable $d$ nor a practical estimate of the exponents.

## Verify

Use elan, Lean 4.28.0 and the pinned Mathlib v4.28.0. From the directory containing `lakefile.toml`, run

~~~sh
lake exe cache get
bash scripts/verify.sh
~~~

The script builds the proof and checks [Audit](checks/Audit.lean) and [Witness](checks/Witness.lean). To also compile the 120 main modules in a fresh directory, check the source hashes and replay the project declarations in the kernel, run

~~~sh
bash scripts/verify.sh --replay
~~~

The latter requires Python 3.9 or later. The reported axioms of the main theorem are `propext`, `Classical.choice` and `Quot.sound`.

## Reading the proof

The paper gives a mathematical proof in Sections 2–14. For the reduction to short queries, see Proposition 13.1 and Section 14. For the construction of a signed update, see Sections 4, 6 and 12. Section 15 discusses verification in Lean separately.

Start with the [top-level statement](WeightedEdmonds.lean), [input and specification](WeightedEdmonds/Algorithm/Input.lean) and [composition](WeightedEdmonds/Algorithm/Composition.lean). The paper uses $n$ for matrix order and $m$ for variable count. In Lean these are `x.m` and `x.n`, respectively. The [proof guide](docs/Lean-map.md) explains how the short-weight procedure, compression, recovery and cost semantics fit together.

## Paper and attribution

Run `bash scripts/build-paper.sh` with pdfLaTeX installed to rebuild the paper. All references are inside the TeX file. See [CITATION.cff](CITATION.cff) for citation metadata.

OpenAI Codex was used extensively in developing the argument, constructing and checking the formalization, researching the literature and preparing the manuscript.
