# Weighted Linear Matroid Parity in Deterministic $\widetilde{O}_{\varepsilon}(nr^{3/2+\varepsilon}\log(2+W))$ Time

[English paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Abstract](paper/abstract.txt) · [BibTeX](paper/citation.bib) · [Paper guide](paper/README.md) · [日本語論文](paper/main-ja.pdf)

**[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X)** · Lean 4.34.1 · [日本語](README.ja.md) · [Main theorem](Elementary15.lean#L21) · [Verification](VERIFICATION.md)

Find a maximum-weight set of column pairs whose columns are jointly independent. The English and Japanese papers give a mathematical proof. The Lean project checks the result and elementary cost for one execution.

## Relation to the earlier papers

This improves the row exponent of the [earlier weighted parity algorithm](https://hexagonmath.org/abs/2701.00763v1) from $5/3+\varepsilon$ to $3/2+\varepsilon$. The idea of calling a weighted solver recursively to build local response bases first arose in the author's work on [linear delta-matroid intersection](https://hexagonmath.org/abs/2701.00775v1). Here each call processes a single digit and returns the final exchange table. Only the outer loop processes all the digits of the input weights.

## Result

An $r\times n$ matrix over a field $F$ has $n=2p$ columns arranged into pairs. The input includes a bijection from pair endpoints to column indices and a signed integer weight for each pair. Return a maximum-weight set of pairs whose columns are jointly independent. The empty set is feasible. The number of pairs chosen is unrestricted.

For every $\varepsilon>0$, the paper gives a deterministic algorithm over arbitrary fields with a zero test. With positive dimensions it uses at most

$$C n r^{3/2+\varepsilon}\bigl(\log(n+r)\bigr)^d \log(2+W)$$

elementary operations. Here $C,d$ depend only on $\varepsilon$, and $W$ is any nonnegative integer upper bound on the absolute weights. The program does not receive $W$. With either dimension zero it returns the constant false mask in constant time.

[`NR15.weighted_linear_matroid_parity_elementary`](Elementary15.lean) states the independence of the selected original columns, optimality, a derivation of the cost and the upper bound for the same evaluation. The output and charge of the program are unique. Other optimum sets can exist. There are no full-rank, field-size or characteristic assumptions. This is a formal existence and complexity proof. The archive supplies no extracted numerical solver or benchmark.

## Check the proof

Run commands from **this directory**, where `lean-toolchain` and `lakefile.toml` reside. Use Linux or WSL with elan, Git, Python 3 and the standard GNU utilities. The first build needs network access for pinned dependencies and substantial time and disk space. The thread count below is a suggested starting point.

```sh
export LEAN_NUM_THREADS=2
bash scripts/replay15.sh --cache --kernel
```

The [script](scripts/replay15.sh) checks the file manifests, fetches the Mathlib cache with `--cache`, builds the proof, runs the audits and replays the kernel check with `--kernel`. Omit `--cache` if the dependencies are ready. For a shorter check, build and inspect the two main statements.

```sh
lake exe cache get
lake build NR15 Elementary15
lake env lean Audit15.lean
lake env lean ElementaryAudit15.lean
```

The axiom reports for both main statements list only `propext`, `Classical.choice` and `Quot.sound`. See [verification and scope](VERIFICATION.md) for exact versions, prior build records, what each check covers and the proof-input digest.

## Where to start

| Question | Entry point |
|---|---|
| What is the elementary operation statement? | [Elementary15.lean](Elementary15.lean), [run rules](Elementary15/Flow.lean), [equivalence](Elementary15/Exact.lean) |
| What do the rank and independence versions say? | [NR15.lean](NR15.lean), [Independence15.lean](Independence15.lean), [NaturalLog15.lean](NaturalLog15.lean) |
| How are the input, output and operation count related? | [Execution15.lean](Execution15.lean), [Scope15.lean](Scope15.lean) |
| Why does the row exponent approach $3/2$? | [Cost/Exponent.lean](NR15/Cost/Exponent.lean), [Boot/Reduce.lean](NR15/Boot/Reduce.lean) |
| How are the phases joined? | [Route/Build.lean](NR15/Route/Build.lean), [Digit/Goal.lean](NR15/Digit/Goal.lean) |
| How are matrix products and elimination charged? | [NR53/FastProduct.lean](NR53/FastProduct.lean), [NR53/FastElimination.lean](NR53/FastElimination.lean) |
| How do I find a dependency? | Download [proof-index15.html](proof-index15.html) and open it locally. The index starts at the rank version of the theorem. |

The [Japanese reduction guide](docs/Reduction15.ja.md), [middle-band guide](docs/Middle15.ja.md) and [cost guide](docs/Cost15.ja.md) link the proofs to individual declarations. [Worked15.lean](Worked15.lean) deduces the output on three pairs $(e_1,e_2),(e_1,e_3),(e_2,e_4)$. Weights $(5,3,3)$ give mask `011`. With $(3,3,-2)$ either `100` or `010` is optimal.

The Lean statement fixes the field before choosing the program and constants. The paper derives uniformity over fields in Lemmas 2.1 and 2.4 and Section 28.3. The two proofs also differ in the upper band. In particular, the paper uses a fixed cutoff on the pivot-invariant mass of a branch in Section 17. Lean uses a cutoff that increases with a counter in [HighSize.lean](NR15/Root/HighSize.lean). The final section on formalization in each manuscript identifies the relevant source files and explains the scope of the check.

## Model and provenance

Field arithmetic and zero tests, basic arithmetic and comparisons on weights and dual variables, index operations and reads and writes of individual entries are charged. The code derives costs of compound operations from these primitives. Bit costs, physical memory layout and word-size limits are outside this model.

The project reuses `NR53`, `UMP` and `OAI` from the earlier weighted development. The new rank theorem does not use the earlier final theorem, as checked by [ProofTrace15.lean](ProofTrace15.lean). The Lake package name is retained from that development. See [LICENSES](LICENSES) for source notices and the previous citation record. The manifest for this distribution, including the bundled UMP sources, is [checks15/proof-inputs.sha256](checks15/proof-inputs.sha256).

For citations use [CITATION.cff](CITATION.cff) and identify the commit or proof-input digest. The verification record distinguishes source compilation, axiom inspection and kernel replay.
