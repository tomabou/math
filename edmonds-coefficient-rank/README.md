# A Deterministic Polynomial-Time Algorithm for Edmonds’ Problem with Bounded Coefficient Rank

**Kazuki Matoya** · Lean 4.28.0 · mathlib v4.28.0

[Main theorem](Main.lean#L59-L76) · [Paper](paper/main.pdf) · [Proof guide](docs/Mathematics.md) · [Cost model](docs/Computation.md) · [日本語](README.ja.md) · [日本語の証明](docs/Proof-ja.md)

**For every fixed $d$, Edmonds’ problem is solvable in deterministic polynomial time over any field when each variable coefficient has rank at most $d$.** This Lean 4 project proves the more general result for commutative rank, including polynomial bit bounds over the rationals.

[Project in `tomabou/math`](https://github.com/tomabou/math/tree/HEAD/edmonds-coefficient-rank) · [Lean theorem on GitHub](https://github.com/tomabou/math/blob/HEAD/edmonds-coefficient-rank/Main.lean#L59)

Let $K$ be any field and consider an explicitly given rectangular pencil

$$
M(x) = A + \sum_{i=1}^{m} x_i B_i,\qquad
A,B_i \in K^{r \times c}.
$$

Fix $d$. If each $B_i$ has rank at most $d$, there is a deterministic algorithm that computes the rank of $M$ over $K(x_1,\ldots,x_m)$ in polynomial time. The constant term $A$, the dimensions, the number of variables and the answer can all grow. In particular, a diagonal pencil with entries $x_1,\ldots,x_m$ has coefficient ranks one and answer $m$.

## Dependence on the coefficient rank

Write $N=r+c+m$. The running time is polynomial in $N$ for each fixed $d$. The degree may depend on $d$ through the number of blocks in a test and the number of coordinates in a move. Section 11 of the [paper](paper/main.pdf) explains why at most $1+(md)^2$ trials per phase suffice to detect any possible rank increase and asks how to find them efficiently. This last observation is discussed in the paper only.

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

For an upper bidiagonal matrix with diagonal $x_1,\ldots,x_m$ and ones just above it, rank at the origin is $m-1$. Increasing it in a single move requires changing all $m$ coordinates. The algorithm first improves a different quantity, the number of nonzero polynomial observations on small ordered tuples of blocks. At a center where this count cannot increase, a bounded number of coordinate changes suffices to witness any possible rank increase. Two well-quasi-order arguments and finite Ramsey theory give a finite list of observations for each fixed $d$.

- [The paper](paper/main.pdf) gives the example, algorithm and mathematical proof in Sections 2–7. [The Lean proof guide](docs/Mathematics.md) follows the dependencies backward from the result.
- [Auditing the computation](docs/Computation.md) traces arrays, searches, elimination, rational bit lengths and the two scalar implementations down to primitive instructions.
- [Examples](Examples.lean) include the pencil $\operatorname{diag}(x,x-1)$ over the two-element field, exact step counts, [the case of a bound on the answer](Examples.lean#L117) and [binary input at the maximum actual entry length](Examples.lean#L162).

The fixed tests are obtained by a classical existence proof. The development does not extract a practical test table, give a uniform polynomial bound when $d$ is an input, or supply an executable rank solver. The Lean theorem concerns the cost of the specified algorithms. Lean elaboration time, machine registers and memory layout are outside this model.

## Manuscript and attribution

The [self-contained TeX source](paper/main.tex) compiles with pdfLaTeX. [The Japanese proof](docs/Proof-ja.md) includes direct links to the formalization. The study builds on the author's mathematical argument and earlier Lean development for fixed coefficient rank. OpenAI Codex assisted with the formalization, the exposition and reference checks. Citation metadata is in [CITATION.cff](CITATION.cff).
