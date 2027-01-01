# A Strongly Polynomial Las Vegas Algorithm for Weighted Linear Matroid Intersection over Arbitrary Fields

[All papers](../README.md) · Run project commands from `weighted-linear-matroid-intersection-nr32/`.

**Kazuki Matoya** · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Main theorem](WLMI.lean) · [Expanded statement](Audit.lean) · [Paper to Lean](docs/paper-map.md) · [Proof guide](docs/technical-note.md) · [Reproduction](docs/audit.md) · [Citation](CITATION.cff) · [日本語](README.ja.md)

[Hexagon 2612.05444](https://hexagonmath.org/2612.05444) · [Guarantees and revision history](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [Compare all 16 papers](../hexagon/README.md)

Given two matrices with the same column labels, which labels should we keep so that both sets of columns are independent and the selected labels have the largest possible total weight?

The manuscript revises [Hexagon 2612.05444v2](https://hexagonmath.org/2612.05444v2) and accompanies its Lean 4 development. One finite program handles two $r\times n$ matrices over any common field with exact zero tests and arbitrary signed real weights. It returns **three optimal answers on every random tape**. Randomness affects running time and may also affect which tied optimum is returned.

For positive dimensions the expected cost is $O(nr^{3/2}\operatorname{polylog}(2r))$ and the worst-case cost is $O(nr^3)$ in the unit-cost arithmetic and comparison model. At fixed row count the dependence on the number of columns is linear. The constants and the logarithmic exponent are independent of the field and of the magnitudes of the inputs.

[Table 1 of the paper](paper/main.pdf) compares the bounds for real and integer weights. With $n=2r$, the fast matrix multiplication implementation of Frank’s algorithm has an $O(n^{1+\omega})$ bound, where $\omega$ is a square matrix multiplication exponent. The expected bound here is $\widetilde{O}(n^{5/2})$, with no dependence on the weight magnitudes.

## Rational inputs and the result added in version 2

Theorems 1.1 and 1.2 hold for the **same program**. If both matrices and all weights are rational, every intermediate scalar has at most $M s^e$ bits on **every random tape**, including in rejected and interrupted trials. Here $s$ is the [explicit input length](WLMI/History/Inputs.lean). The constants $M,e$ are independent of the instance. The program never needs to decide whether its inputs are rational.

One Lean theorem, [`WLMI.uniform_rational`](WLMI.lean), proves the arithmetic bounds and the rational bit bound together. The [proof of the bit bound](paper/rational.tex) uses a modified sampler, common denominators, maximal minors and checks on matrix updates. The [end of Section 11](paper/binary.tex) derives polynomial worst-case bit time on a multitape Turing machine. This simulation is a mathematical argument. [Section 12](paper/audit.tex) describes the formal verification.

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

[`WLMI.uniform_rational`](WLMI.lean) fixes the constants and the compiler before the dimensions, scalar type, matrices and weights. Its first clause gives [`WLMI.uniform`](WLMI.lean), the arithmetic theorem. The second specializes the same compiler to rational data and adds the binary guarantee. The statement uses the namespace and open declarations of that file.

```lean
theorem uniform_rational :
    ∃ (C d D M e : ℕ) (p : Compiler),
    (∀ (r n : ℕ) (K : Type u) [Field K] [DecidableEq K] (x : Input K r n),
      (∀ ξ : Tape p r n, Optimal x (run p x ξ).1 ∧
        (run p x ξ).2 ≤ D * max 1 n * (max 1 r)^3) ∧
      expectation p x ≤ (C:ℝ) * (max 1 n : ℕ) * (max 1 r : ℕ) *
        Real.sqrt (max 1 r : ℕ) * (Nat.clog 2 (2*max 1 r) : ℝ)^d) ∧
    (∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ),
      let x := WeightBits.input A B w
      expectation p x ≤ (C:ℝ) * (max 1 n : ℕ) * (max 1 r : ℕ) *
        Real.sqrt (max 1 r : ℕ) * (Nat.clog 2 (2*max 1 r) : ℝ)^d ∧
      ∀ ξ : Tape p r n,
        Optimal x (run p x ξ).1 ∧ (run p x ξ).2 ≤ D * max 1 n * (max 1 r)^3 ∧
        History.BinaryRun p x ξ (M * (History.inputBits A B w)^e))
```

[`History.BinaryRun`](WLMI/History/BinaryRun.lean) bounds setup values, random-source sizes, generated literals, both sides of every executed primitive and the final value. The bound includes scalars nested inside compound values. [`BinaryRun.at_event`](WLMI/History/Numerals.lean) measures each rational by the combined binary lengths of its signed reduced numerator and positive denominator. Even values held in real registers have rational representations in this case. [`WLMI.uniform_trace`](WLMI.lean) gives a more detailed bound, including the number of recorded events and the sum of their scalar widths. [`BinaryRun.widest`](WLMI/History/Numerals.lean) permits the widest scalar at each event in this sum.

[The input specification](WLMI/Spec.lean) uses mathlib's `LinearIndependent`. The theorem `basis_iff` identifies common independence of size $r$ with the nonvanishing of both maximal minors. The [output specification](WLMI/Readout.lean) reads the membership arrays. The [run function](WLMI/ReportRun.lean) returns the report and the cost of producing it. The expectation averages that same cost over all fair bit strings of the prescribed length.

The theorem includes zero dimensions, rank-deficient inputs and $n<r$. With zero rows the empty set is a feasible basis. With fewer columns than rows no set of size $r$ exists. [Lean edge cases](tests/EdgeCases.lean) derive these facts about the program and check the different answers when the only available column has negative weight.

## Reproduce the proof

Run these commands from a trusted checkout of `tomabou/math` in the `weighted-linear-matroid-intersection-nr32` directory on Linux with Bash, Git, Python 3.10+, GNU coreutils and [elan](https://github.com/leanprover/elan). The first Lean run downloads the [pinned toolchain](lean-toolchain) and [dependencies](lake-manifest.json) as needed.

```bash
bash replay.sh --check    # offline file inventory and local import closure
bash replay.sh            # build, expanded statement, audits and examples
bash replay.sh --release  # all of the above, plus fresh kernel replay
```

The last command also runs `leanchecker -v --fresh WLMI`. The [version 2 verification record](docs/verification-v2.txt) includes the joint statement, axiom dependencies and replay result. The [audit guide](docs/audit.md) explains the scope of these checks and how to verify the source indexes. The [version 1 record](verification.txt) is preserved for comparison.

## Reading the proof

The [section index](docs/paper-map.md) links each named mathematical and computational step in the paper to the Lean source. The [paper directory](paper/) contains the compiled PDF, the source files and the build instructions.

| Question | Entry points |
|---|---|
| What operations can the program perform? | [Program generator](WLMI/Language/SetupRun.lean), [instructions](WLMI/Language/Instructions.lean), [interpreter](WLMI/Language/InterpretTree.lean) |
| Why does a successful trial give the correct result? | [Candidate checks](WLMI/Trials/Screen.lean), [wide-input certificates](WLMI/Reduction/Gate.lean) |
| Where does the expected bound come from? | [Success of a trial](WLMI/Trials/Single.lean), [repetition](WLMI/Random/Runtime.lean), [deterministic fallback](WLMI/Fallback/SolverCost.lean) |
| How are arbitrary weights and large matrix operations handled? | [Scale selection](WLMI/Weights/Scales.lean), [recursion](WLMI/Recursion/LongSolve.lean), [matrix products](WLMI/Products/SemiUniform.lean) |
| Why does one finite program suffice? | [Generation](WLMI/Prepared.lean), [preparation cost](WLMI/PreparationBound.lean), [field transfer](WLMI/FullRun.lean) |
| Where do multiplication and inversion occur? | [Source index](docs/operand-sites.md), [trace semantics](WLMI/History/Interpreter.lean), [local estimate](WLMI/SetupHeight/Bounds.lean) |
| How are arbitrary tapes covered? | [Compiled products](WLMI/NumberHeight/Supply.lean), [digit searches](WLMI/ColorHeight/AllTerms.lean), [all timed candidates](WLMI/NumberHeight/Whole.lean), [whole execution](WLMI/History/Total.lean) |

## Scope and provenance

The proof counts scalar field operations, zero tests, real arithmetic including multiplication and reciprocal, comparisons, index operations, array accesses, control flow and fair random bits. It charges for generating the dimension-specific code, reading the input and writing the output. The rational analysis allows polynomial-length registers. It makes no claim about fixed machine words or wall-clock performance. The proof uses classical choice to establish existence of a finite program. The distribution contains proof sources and replay tools, with no prebuilt numerical solver.

The formal development and exposition used AI assistance. The formalization starts from a Japanese research draft on the arbitrary-field problem. The [technical note](docs/technical-note.md) describes the correspondence with the formal proof. The related [deterministic Word RAM result](../weighted-linear-matroid-intersection) concerns a fixed finite field and bounded integer weights under a different cost model.

The [OAI](OAI/) tensor sources are vendored from [this upstream revision](https://github.com/tomabou/math/tree/8cd450e01a02f2328b3f5060ef1c69c02cdb700a/OAI). Their [origin record](LICENSES/OAI-ORIGIN) and [Apache 2.0 terms](LICENSES/OAI-Apache-2.0.txt) apply to that source tree. Dependency revisions are recorded in the Lake manifest.
