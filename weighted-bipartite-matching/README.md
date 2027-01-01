# Strongly Polynomial Weighted Bipartite Matching in $O(m\sqrt{n})$ Operations

[All papers](../README.md) · Run project commands from `weighted-bipartite-matching/`.

**Kazuki Matoya** · [Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Main theorem](BitBound/Main.lean) · [Proof map](docs/proof-map.md) · [Verification](verification/README.md) · [日本語](README.ja.md)

[Hexagon 2612.05948](https://hexagonmath.org/2612.05948) · [Guarantees and revision history](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [Compare all 16 papers](../hexagon/README.md)

An edge list gives the sizes of the two sides and $m$ numbered edges on a total of $n$ vertices. Each edge has an arbitrary real weight. One deterministic program returns two answers in **$O(1+m\sqrt n)$ arithmetic and comparison operations**.

| Output | Guarantee |
|---|---|
| Perfect | Minimum total cost among perfect matchings, or `none` exactly when infeasible |
| Unrestricted | Maximum total weight among all matchings, including the empty matching |

The answers use original input records. Negative costs, ties, parallel edges, isolated vertices, unequal sides and empty inputs are allowed. For example, on a $2\times2$ graph with weights $c_{00}=5$, $c_{01}=3$, $c_{10}=1/2$ and $c_{11}=-1/2$, the cheapest perfect matching uses the two off-diagonal edges and costs $7/2$. The heaviest unrestricted matching takes only edge $(0,0)$ and weighs $5$.

## Verify the artifact

Install Git and [elan](https://lean-lang.org/install/manual/). Open a Bash shell in this directory and run

```sh
bash scripts/cache.sh
bash verify.sh
```

The first command fetches the mathlib cache for the imports used here. It needs network access on a fresh checkout. The second builds the project, audits the theorem statements and axioms, rechecks the logical declarations with Lean's kernel, and runs the rational examples. To build the manuscript separately, run `bash scripts/paper.sh`. On a machine with limited resources, set `export LEAN_NUM_THREADS=2` before building. Allow several gigabytes for replay.

The [toolchain](lean-toolchain) is Lean 4.24.0. The [Lake manifest](lake-manifest.json) pins mathlib v4.24.0 at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and its dependencies. For the core operation bound alone use `lake build WeightedMatching`. For the full theorem build both libraries.

```lean
import BitBound

#check WM.weighted_bipartite_matching_full
#check WM.program
#print axioms WM.weighted_bipartite_matching_full
```

The [axiom report](verification/audit.txt) lists `propext`, `Classical.choice` and `Quot.sound`. The [replay](verification/replay.txt) covers 19,269 declarations. See the [verification notes](verification/README.md) for the trusted dependencies, memory requirements and the scope of the 778 examples.

## What the theorem says

[`WM.weighted_bipartite_matching_full`](BitBound/Main.lean) fixes the constant and the program before the input. Its witness is [`WM.program`](WeightedMatching/Main.lean). For every [well-formed instance](WeightedMatching/Problem.lean), evaluation terminates. Every initial scratch state gives the same observed output lists and operation count $T$. Tied instances can have several optimal matchings.

- [`Code.run`](WeightedMatching/Code.lean) and [`Cmd.run`](WeightedMatching/RAM/Code.lean) compute the result and time by evaluating the same syntax. The basic operations are exact scalar arithmetic, comparisons, index arithmetic and constant-size cell operations. Dense vector updates, searches, set operations and initialization are implemented by charged subprograms.
- The proven bound is $T\le C(1+m\lfloor\sqrt n\rfloor)$. A separate [adjacency-list theorem](WeightedMatching/Adjacency.lean) includes a scan of the two sides and gives $O(1+n+m\sqrt n)$.
- The [scalar trace](BitBound/Trace.lean) has length at most $3T$. For a rational input of binary length $B$ embedded in the real program, with blank initial memory, each recorded number has an integer numerator and a positive denominator bounded in magnitude by $2^{P_C(B)}$, where $P_C(B)=2(2(B+C(1+2B^2)+1))^9$.

This is an exact, unit-cost arithmetic result. The real program is `noncomputable` in Lean because it assumes exact real primitives. The theorem includes multiplication and division. It gives no bit-time or floating-point accuracy bound.

## How the reduction works

After parallel-edge simplification and a feasibility search, the weighted step keeps all optima of the simplified graph and leaves only edges on which every surviving perfect matching is optimal. The second unweighted search returns one of them. A mirror construction gives the unrestricted objective.

The dynamic branch uses a clipped logarithmic potential, simultaneous pricing and direction queries, and an amortized bound on the number of reported coefficient changes. The reduction takes $O((m_0+1)^{5/4})$ operations on a feasible simple graph with $m_0$ edges. The final exponent follows from $m_0\le n^2$ and the unweighted searches.

**Practical scope.** The fixed constants are extremely large. The [size test](WeightedMatching/Gate/Tests.lean) selects exact augmentations for every feasible internal input with at most $2^{7600}$ edges. The formal proof covers both branches. The executable checks use a rational specialization of the small branch. The paper's comparison with integer-weight algorithms is in [Table 1](paper/main.pdf).

## Reading and citing

- [Section-by-section proof map](docs/proof-map.md) and [Japanese technical guide](Guide.ja.md)
- [Offline declaration index](ProofIndex.html) with embedded source and dependency navigation. Download the file and open it locally in a recent browser. The interface is in Japanese.
- [Manuscript build instructions](paper/README.md) and [citation metadata](CITATION.cff)
- [Proof checksums](PROOF-SHA256SUMS) and [complete release checksums](SHA256SUMS)

Please cite the manuscript and include the revision of the formalization that you used. AI tools assisted with the mathematical development, Lean formalization, manuscript preparation and consistency checks. External Lean packages are fetched through Lake and retain their own licenses.
