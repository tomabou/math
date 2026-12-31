# Weighted linear matroid parity

**Kazuki Matoya** · [日本語](README.ja.md) · [Paper](paper/main.pdf) · [日本語論文](paper/main-ja.pdf) · [Reproduce the proofs](docs/VERIFICATION.md)

Given a full-row-rank matrix with $m$ rows and $n$ columns partitioned into weighted pairs, find a basis made of whole pairs of minimum total weight, or report infeasibility. Here $n$ counts columns, so there are $n/2$ pairs.

For every fixed $\varepsilon>0$ and positive $m$ the deterministic running time is

$$
O_{\varepsilon}\!\left(mn^{5/2+\varepsilon}\right).
$$

| Model | Assumptions | Lean entry point |
|---|---|---|
| Arithmetic RAM | Arbitrary field with equality. Prices in a linearly ordered abelian group with exact halving and a positive unit. | [PortEpochWeightedParityMain](Lean/PortEpochWeightedParityMain.lean) |
| Word RAM | Fixed finite field, integer weights of magnitude at most $(n+2)^d$ for fixed $d$. The constant may depend on the field and $d$. | [WordCPUMain](word-ram/Lean/WordCPUMain.lean) |

The word theorem also allows zero rows, with the empty answer. The arithmetic theorem counts exact operations. It does not bound bit complexity over the rationals.

## Reading the paper

[A deterministic $O_\varepsilon(mn^{5/2+\varepsilon})$ algorithm for weighted linear matroid parity](paper/main.pdf) gives a mathematical proof in full. No knowledge of Lean is needed. The two language versions have matching theorem, equation and figure numbers.

* **Sections 1–2** compare the weighted and unweighted bounds and follow a four-pair example. The cheapest pair enters and then leaves the basis. The concept section explains why the algorithm advances by one pair at a time and how the square-root batch size arises.
* **Sections 3–7** prove optimality by a determinant and odd cuts. They describe the search, handle cancellation at a simultaneous event, and show how a pivot preserves the passages through nested blossoms.
* **Sections 8–9** bound the number of matrix probes, group repeated changes of basis and implement exact tie breaking on short words.
* **Section 10** treats independent pairs without a spanning constraint and describes the scope of the machine proofs.

[English source](paper/main.tex) · [Japanese source](paper/main-ja.tex) · [Build the PDFs](paper/README.md)

## Reproducing the results

The two Lake projects have separate build directories. Each proves correctness and an instruction bound for executions of a specified machine. The paper gives a local, child-first argument for augmentation. The formal programs use a block construction. See the [correspondence guide](docs/LEAN-MAP.md) for the exact statements and the differences.

| Goal | Where to start |
|---|---|
| Check the sources, rebuild and replay the theorems | [Verification guide](docs/VERIFICATION.md) · [検証手順](docs/VERIFICATION.ja.md) |
| Follow the arithmetic program | [Technical note](docs/TECHNICAL-NOTE.md) · [日本語の証明概要](PROOF-OVERVIEW.ja.md) |
| Follow the word program | [Technical note](word-ram/docs/TECHNICAL-NOTE.md) · [日本語の証明概要](word-ram/PROOF-OVERVIEW.ja.md) |
| Run the examples or check small instances by enumeration | [Python reference implementation](reference/README.md) |

The small-instance implementation uses direct scans and exact prime-field operations. Its purpose is to inspect the mathematical argument. The complexity theorems apply to the algorithms described in the paper and to the corresponding formal machine statements.

## Sources and citation

The Lean sources preserve the arithmetic and word developments from commit `0c5c9c4c16132c5a461b80d050204c52478350e8` of `tomabou/weighted-linear-matroid-parity`. Both projects pin Lean and Mathlib. The bundled matrix multiplication dependency carries its own [provenance](LICENSES/OAI-ORIGIN) and [Apache 2.0 license](LICENSES/OAI-Apache-2.0.txt). These notices concern that dependency.

Please cite Kazuki Matoya, *A deterministic $O_\varepsilon(mn^{5/2+\varepsilon})$ algorithm for weighted linear matroid parity*. A [citation file](CITATION.cff) is included. When citing a particular formalization, include the revision and the relevant declaration from the correspondence guide.

The arithmetic algorithm and its formal proof were developed with AI assistance. OpenAI Codex was used to prepare the mathematical exposition, translations and example checks.
