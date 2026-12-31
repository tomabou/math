# A Deterministic Polynomial-Time Algorithm for Edmonds' Problem with Bounded Coefficient Rank

**Kazuki Matoya** · Lean 4.28.0 · mathlib v4.28.0 · Project 0.2.0

[Hexagon 2612.09187](https://hexagonmath.org/2612.09187) · [TeX](paper/main.tex) · [Guarantees and revision history](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [Compare all 14 papers](https://github.com/tomabou/math/blob/main/hexagon/README.md)

[English paper](paper/main.pdf) · [日本語論文](paper/main-ja.pdf) · [Main theorem](Main.lean#L59-L77) · [Verification](docs/Verification.md) · [日本語](README.ja.md)

**For every fixed $d$, Edmonds’ problem is solvable in deterministic polynomial time over any field when each variable coefficient has rank at most $d$.** This Lean 4 project proves the more general result for commutative rank, including polynomial bit bounds over the rationals.

**Reading the proof.** Start with the [English guide, pp. 7–9](paper/main.pdf#page=7) or the [Japanese guide, pp. 8–9](paper/main-ja.pdf#page=8). A three-variable example explains how one move can help even when the rank stays fixed. The guide introduces the two well-quasi-orders and the role of finite Ramsey theory before the proofs in Sections 6 and 7.

[Proof guide](docs/Mathematics.md) · [Cost model](docs/Computation.md) · [Worked examples in Lean](ReadingExamples.lean) · [論文と Lean の対応](docs/Lean-map-ja.md) · [Changes](CHANGELOG.md)

Let $K$ be any field and consider an explicitly given rectangular pencil

$$
M(x) = A + \sum_{i=1}^{m} x_i B_i,\qquad
A,B_i \in K^{r \times c}.
$$

Fix $d$. If each $B_i$ has rank at most $d$, there is a deterministic algorithm that computes the rank of $M$ over $K(x_1,\ldots,x_m)$ in polynomial time. The constant term $A$, the dimensions, the number of variables and the answer can all grow. In particular, a diagonal pencil with entries $x_1,\ldots,x_m$ has coefficient ranks one and answer $m$.

## Dependence on the coefficient rank

Write $N=r+c+m$. The running time is polynomial in $N$ for each fixed $d$. The degree may depend on $d$ through the number of blocks in a test and the number of coordinates in a move. [Section 11 of the paper](paper/main.pdf#page=30) explains why at most $1+(md)^2$ trials per phase suffice to detect any possible rank increase and asks how to find them efficiently. This last observation is discussed in the paper only.

## What Lean proves

[`BoundedRank.fixed_coefficient_rank`](Main.lean#L59) chooses fixed tests, a support bound, two polynomials, a plan for computing loop counts and capacities, and three programs **before** it quantifies the field, dimensions and entries. The variable count $m$ is called `n` in Lean.

| Program | Guarantee |
| --- | --- |
| [General field](AlgorithmField.lean#L102) | The program returns the formal rank within $T_d(N)$ steps. It implements arithmetic in $K(t)$ by coefficient arrays and operations in $K$, so it also works over finite fields. |
| [Direct rational](AlgorithmRational.lean#L88) | The same time bound holds over $\mathbb Q$. For every valid bound $H$ on the input bits per entry, $P_d(N+H)$ bounds intermediate bit lengths, including unreduced pairs and Euclidean remainders. This program does not take $H$ as input. |
| [Binary rational](BinaryRank.lean#L30) | For the same bound $H$, each input cell holds a sign and two $H$-bit words for the numerator magnitude and the positive denominator. The program returns the direct run's answer within $P_d(N+H)$ steps, including padding. The code contains no field instructions, even in untaken branches. |

All three programs terminate within their bounds even if the rank promise fails. The promise is used for correctness. The binary program retains unit costs for index operations and single-cell array access. The [formal model](ModelMachine.lean#L151) is high-level pseudocode with bounded loops. The [interpreter](ModelMachine.lean#L196) returns a single record containing the result, charged steps and peak scalar height. It has no instruction for assigning a cost to an arbitrary function. The [preliminary calculation](AlgorithmPlan.lean#L30) is also charged.

## Verify

Install [elan](https://github.com/leanprover/elan) and Git. From the root of `tomabou/math`, run the following commands in Bash.

```sh
cd edmonds-coefficient-rank
bash scripts/verify.sh --cache
```

The script uses the pinned [toolchain](lean-toolchain) and [dependency versions](lake-manifest.json). It tries the mathlib cache, falls back to a source build, checks the axiom dependencies of the project and runs `leanchecker` on every local module. Add `--fresh` for a separate kernel replay of `Main` and its imports starting from an empty environment. See [verification details](docs/Verification.md) for the individual commands and scope.

From inside `edmonds-coefficient-rank`, a shorter check builds the project and prints the main theorem’s axioms.

```sh
lake build
lake env lean Main.lean
```

## Why the search moves its center

For an upper bidiagonal matrix with diagonal $x_1,\ldots,x_m$ and ones just above it, rank at the origin is $m-1$. Increasing it in a single move requires changing all $m$ coordinates. The algorithm first improves a different quantity, the number of nonzero polynomial observations on small ordered tuples of blocks. Once no small regular move can increase this count, any possible rank increase can be witnessed by changing fewer than $L(d)$ coordinates from the chosen center ([Theorem 3](paper/main.pdf#page=6)). Two well-quasi-order arguments and finite Ramsey theory give a finite list of observations for each fixed $d$.

- [The paper](paper/main.pdf) gives the example, algorithm and mathematical proof in Sections 2–7. [The Lean proof guide](docs/Mathematics.md) follows the dependencies backward from the result.
- [Auditing the computation](docs/Computation.md) traces arrays, searches, elimination, rational bit lengths and the two scalar implementations down to primitive instructions.
- [Examples](Examples.lean) include the pencil $\operatorname{diag}(x,x-1)$ over the two-element field, exact step counts, [the case of a bound on the answer](Examples.lean#L117) and [binary input at the maximum actual entry length](Examples.lean#L162).

[Section 7.6](paper/main.pdf#page=17) describes a finite procedure for preparing the tests. The Lean proof establishes their existence for each fixed $d$. The development does not extract a practical test table, give a uniform polynomial bound when $d$ is an input, or supply an executable rank solver. The Lean theorem concerns the cost of the specified algorithms. Lean elaboration time, machine registers and memory layout are outside this model.

## Papers, source and citation

| Language | PDF | Standalone TeX | Proof guide |
| --- | --- | --- | --- |
| English | [32 pages](paper/main.pdf) | [pdfLaTeX](paper/main.tex) | [From the theorem to the proof](docs/Mathematics.md) |
| 日本語（英語第2版の訳） | [全33ページ](paper/main-ja.pdf) | [LuaLaTeX](paper/main-ja.tex) | [日本語の解説](docs/Proof-ja.md) |

The [Hexagon record](https://hexagonmath.org/2612.09187) identifies the paper across revisions. The mathematical statement and all 94 earlier Lean modules are unchanged from [the initial formalization](https://github.com/tomabou/math/tree/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank). The [ReadingExamples](ReadingExamples.lean) module depends on the main theorem's file and is checked separately from its proof. The [verification guide](docs/Verification.md) explains how to check the declarations and build both manuscripts.

Kazuki Matoya, *A Deterministic Polynomial-Time Algorithm for Edmonds’ Problem with Bounded Coefficient Rank*, Hexagon 2612.09187. The [English manuscript](paper/main.pdf) revises [Hexagon version 2](https://hexagonmath.org/2612.09187v2) ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). The [Japanese translation](paper/main-ja.pdf) accompanies version 2. The revised English text adds comparisons with related work and instructions for checking the proofs. [CITATION.cff](CITATION.cff) records the software version. OpenAI Codex was used in the Lean development, manuscript preparation and revision, reference checks, Japanese translation and additional examples.
