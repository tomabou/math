# A Strongly Polynomial Las Vegas Algorithm for Weighted Linear Matroid Intersection over Arbitrary Fields

**Kazuki Matoya** · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Main theorem](WLMI.lean) · [Expanded statement](Audit.lean) · [Paper to Lean](docs/paper-map.md) · [Proof guide](docs/technical-note.md) · [Reproduction](docs/audit.md) · [Citation](CITATION.cff) · [日本語](README.ja.md)

Given two matrices with the same column labels, which labels should we keep so that both sets of columns are independent and the selected labels have the largest possible total weight?

This repository contains the Lean 4 formalization of the paper. One finite program handles two $r\times n$ matrices over any common field with exact zero tests and arbitrary signed real weights. It returns **three optimal answers on every random tape**. Randomness affects running time and may also affect which tied optimum is returned.

For positive dimensions the expected cost is $O(nr^{3/2}\operatorname{polylog}(2r))$ and the worst-case cost is $O(nr^3)$ in the unit-cost arithmetic and comparison model. At fixed row count the dependence on the number of columns is linear. The constants and the logarithmic exponent are independent of the field and of the magnitudes of the inputs.

[Table 1 of the paper](paper/main.pdf#page=1) compares the bounds for real and integer weights. With $n=2r$, the fast matrix multiplication implementation of Frank’s algorithm has an $O(n^{1+\omega})$ bound, where $\omega$ is a square matrix multiplication exponent. The expected bound here is $\widetilde{O}(n^{5/2})$, with no dependence on the weight magnitudes.

## Three objectives, one run

Let $A$ and $B$ have columns indexed by the same set $E$. A common independent set $S$ consists of labels such that the columns of $A$ indexed by $S$ are linearly independent, and the same holds for $B$. The score is the sum of the real weights of its labels.

| Result | Objective | Output |
|---|---|---|
| Common basis | Maximize score subject to common independence and size $r$ | A membership array, or `none` exactly when infeasible |
| Largest | Maximize cardinality, breaking ties by score | A membership array |
| Free | Maximize score with no cardinality requirement | A membership array |

For example, take two coordinate vectors $e_1,e_2$ in dimension two. The field can have characteristic two. The weights are still real.

| Label | Column in $A$ | Column in $B$ | Weight |
|---:|:---:|:---:|---:|
| 0 | $e_1$ | $e_1$ | 10 |
| 1 | $e_1$ | $e_2$ | 5 |
| 2 | $e_2$ | $e_1$ | 3 |
| 3 | $e_2$ | $e_2$ | −4 |

The two feasible bases are $\{0,3\}$ and $\{1,2\}$. They score 6 and 8. Both size-prioritized answers therefore select labels 1 and 2. The free answer takes label 0 alone, scoring 10. Removing negative columns at the outset would change the feasible bases.

## The exact Lean claim

[WLMI.uniform](WLMI.lean) fixes the program and constants **before** the dimensions, scalar type, matrices and weights are supplied. Here is its statement in the namespace and open declarations of that file.

```lean
theorem uniform :
    ∃ (C d D : ℕ) (p : Compiler), ∀ (r n : ℕ) (K : Type u) [Field K] [DecidableEq K]
      (x : Input K r n),
      (∀ w : Tape p r n, Optimal x (run p x w).1 ∧
        (run p x w).2 ≤ D * max 1 n * (max 1 r)^3) ∧
      expectation p x ≤ (C:ℝ) * (max 1 n : ℕ) * (max 1 r : ℕ) *
        Real.sqrt (max 1 r : ℕ) * (Nat.clog 2 (2*max 1 r) : ℝ)^d
```

[The input specification](WLMI/Spec.lean) uses mathlib's `LinearIndependent`. The theorem `basis_iff` identifies common independence of size $r$ with the nonvanishing of both maximal minors. The [output specification](WLMI/Readout.lean) reads the membership arrays. The [run function](WLMI/ReportRun.lean) returns the report and the cost of producing it. The expectation averages that same cost over all fair bit strings of the prescribed length.

The theorem includes zero dimensions, rank-deficient inputs and $n<r$. With zero rows the empty set is a feasible basis. With fewer columns than rows no set of size $r$ exists. [Lean edge cases](tests/EdgeCases.lean) derive these facts about the program and check the different answers when the only available column has negative weight.

## Reproduce the proof

Run these commands from a trusted checkout of `WMI_strong_nr32` on Linux with Bash, Git, Python 3.10+, GNU coreutils and [elan](https://github.com/leanprover/elan). The first Lean run downloads the [pinned toolchain](lean-toolchain) and [dependencies](lake-manifest.json) as needed.

```bash
bash replay.sh --check    # offline file inventory and local import closure
bash replay.sh            # build, expanded statement, audits and examples
bash replay.sh --release  # all of the above, plus fresh kernel replay
```

The last command also runs `leanchecker -v --fresh WLMI`. See the [audit guide](docs/audit.md) for the scope of each check and the [original verification record](verification.txt) for the recorded statement and axiom dependencies.

## Reading the proof

The [section index](docs/paper-map.md) links each named mathematical and computational step in the paper to the Lean source. The [paper directory](paper/) contains the compiled PDF, the source files and the build instructions.

| Question | Entry points |
|---|---|
| What operations can the program perform? | [Program generator](WLMI/Language/SetupRun.lean), [instructions](WLMI/Language/Instructions.lean), [interpreter](WLMI/Language/InterpretTree.lean) |
| Why does a successful trial give the correct result? | [Candidate checks](WLMI/Trials/Screen.lean), [wide-input certificates](WLMI/Reduction/Gate.lean) |
| Where does the expected bound come from? | [Success of a trial](WLMI/Trials/Single.lean), [repetition](WLMI/Random/Runtime.lean), [deterministic fallback](WLMI/Fallback/SolverCost.lean) |
| How are arbitrary weights and large matrix operations handled? | [Scale selection](WLMI/Weights/Scales.lean), [recursion](WLMI/Recursion/LongSolve.lean), [matrix products](WLMI/Products/SemiUniform.lean) |
| Why does one finite program suffice? | [Generation](WLMI/Prepared.lean), [preparation cost](WLMI/PreparationBound.lean), [field transfer](WLMI/FullRun.lean) |

## Scope and provenance

The proof counts scalar field operations, zero tests, real arithmetic including multiplication and reciprocal, comparisons, index operations, array accesses, control flow and fair random bits. It charges for generating the dimension-specific code, reading the input and writing the output. The theorem bounds operation counts. Word widths, bit growth for rational data, memory usage and wall-clock performance lie outside its scope. The proof uses classical choice to establish the existence of a finite program. The distribution contains proof sources and replay tools, with no prebuilt numerical solver.

The formal development and exposition used AI assistance. The formalization starts from a Japanese research draft on the arbitrary-field problem. The [technical note](docs/technical-note.md) describes the correspondence with the formal proof. The related [deterministic Word RAM result](https://github.com/tomabou/weighted-linear-matroid-intersection) concerns a fixed finite field and bounded integer weights under a different cost model.

The [OAI](OAI/) tensor sources are vendored from [this upstream revision](https://github.com/tomabou/weighted-linear-matroid-intersection/tree/8cd450e01a02f2328b3f5060ef1c69c02cdb700a/OAI). Their [origin record](LICENSES/OAI-ORIGIN) and [Apache 2.0 terms](LICENSES/OAI-Apache-2.0.txt) apply to that source tree. Dependency revisions are recorded in the Lake manifest.
