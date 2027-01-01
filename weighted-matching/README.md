# A Strongly Polynomial Las Vegas Algorithm for Weighted Matching in General Graphs

**Kazuki Matoya** · [English paper](paper/main.pdf) · [日本語論文](paper/main-ja.pdf) · [日本語 README](README.ja.md) · [Proof map](docs/proof-map.md)

[Hexagon 2612.09194](https://hexagonmath.org/2612.09194) · [English TeX](paper/main.tex) · [Japanese TeX](paper/main-ja.tex) · [Guarantees and revision history](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [Compare all 14 papers](https://github.com/tomabou/math/blob/main/hexagon/README.md)

One Las Vegas algorithm computes a maximum-weight matching and a minimum-cost perfect matching of the same undirected graph. It detects when a perfect matching is impossible. The Lean 4 proof establishes **strong polynomiality** for this program. It bounds the number of operations independently of the weights and proves polynomial bounds on the sizes of intermediate numbers for rational input.

Fix $\varepsilon>0$. Let $n$ be the number of vertices, $m$ the number of input edge records, including loops and parallel edges, and $T$ the number of elementary operations in one run. The constants $C>0$ and $K>0$ depend only on $\varepsilon$.

| Guarantee for arbitrary real weights | Bound |
| --- | --- |
| Expected operation count under independent fair bits | $\mathbb{E}[T]\le C(1+mn^{1/2+\varepsilon})$ |
| Every initial workspace and every pair of bit streams | $T\le C(1+mn^{1+\varepsilon})$ |
| Bound in terms of the number of edges alone, on every run | $T^{10}\le K(m+1)^{21}$ |

Every run terminates and returns correct answers. The counts include preprocessing, both optimizations, individual random-bit reads and recovery of the original edge records.

## The result in Lean

[`GM.main`](GeneralMatching/Main.lean) fixes the parameters of [one program](GeneralMatching/Program.lean) before quantifying over graphs, workspaces and random streams.

```lean
theorem main {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : WM.Near.Plan) (H : ℕ) (C : ℝ) (K : ℕ),
      0 < C ∧ 0 < K ∧ StronglyPolynomial ε C K (program p H)
```

The five fields of [`GM.StronglyPolynomial`](GeneralMatching/Main.lean) connect the execution, the bound in terms of $m$, the arithmetic trace, intermediate bit lengths and output size. [Statement.txt](Statement.txt) shows the definitions Lean checks.

- [`GM.Graph` and `GM.Correct`](GeneralMatching/Problem.lean) specify finite edge lists with distinct natural-number identifiers, endpoints in range and arbitrary real weights. Vertices are numbered from $0$ to $n-1$. Empty inputs, isolated vertices, parallel edges, loops, ties and negative weights are allowed. A matching cannot use a loop.
- The first output is `none` exactly when no perfect matching exists. Otherwise it is `some M` with minimum total cost among perfect matchings. The second output maximizes total weight among **all** matchings, including the empty matching.
- [`GM.Guarantee`](GeneralMatching/Fresh/Guarantee.lean) relates the output and operation count from one evaluation. Both depend only on the input and two finite bit prefixes. The program [computes the prefix lengths](GeneralMatching/Fresh/Shape.lean) and [reads each bit separately](GeneralMatching/Fresh/Read.lean), including unused rows. The expectation is the exact uniform average over the product of the prefix spaces.

The algorithm maintains a forest of odd sets and a sparse record of tight edges. Each mark on a root reserves one occasion on which that root can be left exposed in a collection of maximum-cardinality matchings of the record. Counting these reservations gives a measure of progress even when a price update leaves the deficiency unchanged. If the updated record fails its structural test, the algorithm discards the update and finishes with deterministic augmenting searches from the last valid state.

## Strong polynomiality and rational inputs

Why prove the bound on $T^{10}$ as well? With many isolated vertices, $n$ can be large even when its binary representation is short. After [normalization](GeneralMatching/Reduction.lean) each call has $M\le 4m$ edges and $N\le 2M$ vertices. [`GM.Bits.tune`](GeneralMatching/Bits/Timing.lean) chooses parameters for $\min(\varepsilon,1/10)$. The same program then satisfies the first two bounds and the per-run bound $T=O_\varepsilon((m+1)^{21/10})$. Taking the tenth power gives the integer inequality used in the bit-length proof.

For a rational graph, [`inputBits`](GeneralMatching/Bits/Length/Input.lean) counts the binary digits of $n$ once. For each edge it adds one sign bit and the binary digits of the identifier, both endpoints, the absolute numerator and the positive denominator of the reduced weight. Write $B$ for this count. Zero takes one binary digit. The program operates on the same records with their rational weights embedded exactly in the reals.

| Quantity for the same run | Bound | Lean proof |
| --- | --- | --- |
| Number of entries in the ordered arithmetic trace | $3T$ | [`trace`](GeneralMatching/Main.lean) |
| Bits per entry, including sign and reduced numerator and denominator | $K(B+1)^{19}$ | [`measure` and `powers`](GeneralMatching/Bits/Length/Measure.lean) |
| Sum of bit lengths over all occurrences | $K(B+1)^{21}$ | [`length_bound`](GeneralMatching/Bits/Length/Trace.lean) |
| Encoded length of both exact rational answers together | $4B$ | [`answer_bound`](GeneralMatching/Bits/Length.lean) |

The [trace](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/BitBound/Trace.lean#L15-L87) follows the executed branches. It records numeric constants, operands and results of natural-number and weight arithmetic, comparison operands, array indices and loop counters. The proof uses this list to measure sizes. The algorithm does not store this list. For a fixed input and the two finite random prefixes, [the entire sequence](GeneralMatching/Bits/Invariance.lean) is independent of the initial workspace. [The arithmetic certificate](GeneralMatching/Bits/Certificate.lean) checks the syntax of the general-graph program. For rational input, [the proof](GeneralMatching/Bits/Length/Trace.lean) gives a single list of rationals whose exact real values reproduce that trace for every workspace.

**Bit length measures how much space it takes to represent a number.** The operation bounds use exact unit-cost arithmetic and comparisons. The theorem gives no running time in bit operations, floating-point error bound or wall-clock estimate.

## Reproduce the proof

Install [Lean via elan](https://lean-lang.org/install/) and Git. From the project root, run the following in Bash. The first command downloads the mathlib cache for the modules in [MathlibImports.txt](MathlibImports.txt) and their dependencies. The first build needs network access.

```bash
bash scripts/cache.sh
bash scripts/verify.sh
```

[`verify.sh`](scripts/verify.sh) builds `GeneralMatching`, prints the statement, audits axiom dependencies, checks a separate use of the theorem and runs a kernel replay. Each stage also runs separately after the build.

| Command | Included output |
| --- | --- |
| `lake env lean -DwarningAsError=true Statement.lean` | [Statement.txt](Statement.txt) |
| `lake env lean -DwarningAsError=true Audit.lean` | [Axioms.txt](Axioms.txt) |
| `lake env lean -DwarningAsError=true examples/OneRun.lean` | [Single-run example](examples/OneRun.lean) |
| `lake env lean -DwarningAsError=true --run Replay.lean` | [Kernel.txt](Kernel.txt) |

[Audit.lean](Audit.lean) contains 104 `#print axioms` checks. [Replay.lean](Replay.lean) removes the matching modules from its base environment and replays their logical declarations in dependency order. It rejects new axioms in those modules and checks the axiom dependencies. The [recorded run](Kernel.txt) replayed **27,694 declarations** from **351 local** and **700 imported matching modules**, including `GM.main`. It reported only `propext`, `Classical.choice` and `Quot.sound`. The replay excludes compiler declarations marked `unsafe` or `partial`.

[`Consumer.one_run`](examples/OneRun.lean) is a usage example. It derives the rational case from `GM.main` through its public specification. One statement gives the expected bound from an arbitrary fixed workspace and the complete list of bounds and optimality conditions for each run. The same file verifies the numerical example in Section 9.1. Computing an array index and reading the cell costs 13 operations and records seven numbers with a total length of 40 bits. Both examples are checked separately from the library replay.

To inspect the main result in Lean, use the following.

```lean
import GeneralMatching.Main

#check GM.main
#print GM.StronglyPolynomial
#print GM.Guarantee
#print GM.Bits.LengthBound
#print axioms GM.main
```

The umbrella import `GeneralMatching` also includes the [standalone transportation theorem](GeneralMatching/Directed/Theorem.lean) and the [price update identities](GeneralMatching/Update/Formula.lean).

## Model and dependencies

The project pins [Lean 4.24.0](lean-toolchain), mathlib and [the weighted bipartite matching library](https://github.com/tomabou/weighted_bipartite_matching_near_linear/tree/1c6e41980bf1ffa188b5c19cb06f74e883855f9b) in [the Lake manifest](lake-manifest.json). The latter supplies the costed [pure syntax](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/WeightedMatching/Code.lean), [stateful syntax](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/WeightedMatching/RAM/Code.lean) and dynamic routines used in Appendix A.

The evaluators `Code.run` and `Cmd.run` compute a value and its cost by following the syntax. The instruction set covers scalar arithmetic and comparison, index arithmetic and single-cell operations. Composite procedures are built from these operations. Computations cannot specify their own elapsed time. The exact-real semantics is expressed in Lean using `noncomputable` definitions.

## Paper and citation

The [paper directory](paper/README.md) contains both PDFs, complete LaTeX sources (pdfLaTeX for English and XeLaTeX for Japanese) and vector figures. Section 1 compares Gabow's bound for real weights with integer scaling and illustrates the role of odd sets. Section 2 traces the algorithm, derives the square-root threshold from the mark count and illustrates both outcomes of the structural test. Section 9 proves strong polynomiality. Appendix C and the [proof map](docs/proof-map.md) connect the paper to the Lean declarations.

Use [CITATION.cff](CITATION.cff) or the [BibTeX entry](paper/citation.bib) to cite the manuscript. For reproducibility, include the exact Git commit of the proof you used.

The [preparation note](paper/RECORD.md#preparation-and-attribution) describes AI assistance. The contributor listed on Hexagon is Kazuki Matoya.
