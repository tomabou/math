# From the paper to the Lean proof

[Paper](../paper/main.pdf) · [Main statement](../Delta/Main.lean#L50) · [Replay instructions](../VERIFICATION.md) · [日本語の案内](../README.ja.md)

There are two useful routes through the proof. To check the scope of the theorem, start with the contract below and follow the interpreter. To understand why recovery works, start with the [triangle identity](../Delta/Triangle.lean#L104), then follow the determinant through compression. Both routes meet in the construction of one finite program.

## 1. What is quantified

The namespace is `Delta`. In [`weighted_delta_intersection`](../Delta/Main.lean#L50), fix the ground type, field, exponent, multiplier and confidence parameter. The multiplication hypothesis is a proposition about programs over that field. The conclusion has the following order of quantifiers.

```lean
let N := Fintype.card E
∃ M : Machine E (width N) (repeats N c), ∀ I : Input E F,
  Solves M I c (bound ω C ⌈c⌉₊ N I.size)
```

Read [`Solves`](../Delta/Main.lean#L27) with [`Input.Feas`, `Optimal` and `Success`](../Delta/Input.lean#L37). Soundness and time hold for each individual tape. Success is a [fraction of all bit tapes](../Delta/Confidence.lean#L32). In particular, a feasible input may yield `none` on a bad tape. An empty set returned as a solution carries the distinct tag `some ∅`.

| Specialization | What changes |
|---|---|
| [Ordinary products](../Delta/Main.lean#L69) | The multiplication assumption is discharged at $(\omega,C)=(3,17)$. |
| [Strassen products](../Delta/Strassen.lean#L189) | The [seven-product construction](../Delta/Strassen.lean#L173) gives $(\log_2 7,387)$. |
| [Maximum cardinality](../Delta/Unweighted.lean#L27) | All weights are one and the size parameter is $2N$. |
| [Projected inputs](../Delta/Projected.lean#L411) | One output membership array encodes the public set, both private sets and a padding bit. |

## 2. Why one labeling can guide every choice

For the paper's $A_1,A_2,\widehat S_1,\widehat S_2$, use the fields `A`, `B`, `S`, `T` of [`Input`](../Delta/Input.lean#L18). The polynomial variable $z$ is `Polynomial.X`. The normalized set is called `U` in many proofs. The normalized twist of the first matrix is `I.decode I.S`.

| Paper | Lean entry point | Invariant to inspect |
|---|---|---|
| §2, triangle | [`Example.triangle_formula`](../Delta/Triangle.lean#L104) | A symbolic determinant identity. The numerical enumeration is separate. |
| §3.1, signed weights | [`score_decode`](../Delta/Input.lean#L96), [`minLoss_iff`](../Delta/Input.lean#L115) | Flipping the negative coordinates is an involution. The original score equals a fixed sum minus the loss. |
| Lemma 2 | [`Input.end_det`](../Delta/Encoding.lean#L121), [`end_ord`](../Delta/Encoding.lean#L138) | A nonzero terminal determinant certifies both minors and has order twice the loss. |
| Lemma 3 | [`Iso.quadratic`](../Delta/Quadratic.lean#L42), [`Iso.choice`](../Delta/Quadratic.lean#L82) | The polynomial in one label has discriminant zero. The homogeneous proof also handles an identically zero pencil. |
| Corollary 4 | [`StepOK`](../Delta/Choice.lean#L14), [`Input.step`](../Delta/Choice.lean#L69) | At every partial state there is a forced endpoint of no larger order. Zero has [infinite order](../Delta/Order.lean#L16). |
| Proposition 5 | [`start`](../Delta/Probability.lean#L45), [`release_one`](../Delta/Probability.lean#L87), [`Input.good_label_count`](../Delta/Fixed.lean#L75) | For one inclusion-minimal optimum of normalized size $k$, at least $Q^k(Q-1)^{N-k}$ labelings preserve the best order. |

The count is for the **root event**. Once it holds, any path of safe endpoint choices succeeds. This is why one need not condition fresh probability estimates on earlier choices. The proof of the count uses inclusion-minimality only for the starting state. It allows other optima.

## 3. Why the work can be shared

A [ready problem](../Delta/Compress.lean#L67) has a nonsingular free state and the endpoint inequality for **all** partial states. After a restriction the new matrices might have lost the presentation that yielded the quadratic identity. Readiness is exactly what survives.

| Paper | Lean entry point | Key detail |
|---|---|---|
| Lemma 6 | [`BasisFor.scale`](../Delta/Compress.lean#L19), [`link`](../Delta/Compress.lean#L86), [`child`](../Delta/Compress.lean#L92) | Cross-multiplication removes a common rational factor. Comparisons, including ties and zeros, pass to the child. Absolute orders may change. |
| Algorithm 1 and Lemma 7 | [`solve_half`](../Delta/Recover.lean#L41), [`recover`](../Delta/Recover.lean#L142), [`leaf`](../Delta/Leaf.lean#L101) | The first half leaves the second free. Its decisions give the nonsingular witness needed for the second restriction in parent coordinates. |
| §4.2 | [`initial_mass`](../Delta/Root.lean#L21), [`Input.graph_det`](../Delta/Root.lean#L42) | Using $4N$ columns localizes each omission monomial to two columns. The total shift starts at twice the sum of the absolute weights. |
| Proposition 8 | [`fixed_label_program`](../Delta/Fixed.lean#L48), [`Input.attachedDet_eq`](../Delta/LeafIdentity.lean#L162) | For each public size cap, one trial program handles every instance under the cap and every labeling in the field. The attached-leaf and paired-row determinants agree at every state. |
| Corollary 9 | [`lift`](../Delta/Projected.lean#L296), [`sound`](../Delta/Projected.lean#L283), [`run_eq`](../Delta/Projected.lean#L389) | Lifting chooses a shared parity bit. Restriction recovers the two private witnesses. Reading both twist parities is charged. |

The projected theorem uses $m=N+\lvert X_1\rvert+\lvert X_2\rvert+1$ as the dimension. Its probability lower bound is $1-(m+1)^{-c}$. The linear matroid parity application in §5.1 is a mathematical specialization with a [worked example](../examples/projected.py). It has no separate Lean theorem here.

## 4. Which operations are charged

Start with [`Source` and `Code`](../Delta/Model.lean#L23). Inspect [`Op.step`](../Delta/Model.lean#L82) for arithmetic, [`Question.probe`](../Delta/Gate.lean#L38) for the discrete inputs and [`Machine.run`](../Delta/Machine.lean#L47) for the full path.

- A [`Timed` value](../Delta/Model.lean#L41) carries a result and a natural number. `bind` adds costs along the actual execution. Each arithmetic instruction fetches its sources, performs the operation and writes one result. Each field test fetches a scalar and tests it for zero.
- A [`Plan`](../Delta/Model.lean#L213) is a proof device. Availability of a scalar must be witnessed on all inputs consistent with the branch. [`Plan.realizeWith`](../Delta/Program.lean#L99) realizes a raw plan as code. Its leaf premise requires a bound for the specified terminal operation. [`Plan.extract`](../Delta/Program.lean#L157) uses fixed leaf values.
- [`MulProgram`](../Delta/MatrixProgram.lean#L127) requires a costed program for every square size including copying the product. [`MulProgram.certified`](../Delta/MatrixProgram.lean#L134) and [`Plan.lower`](../Delta/Simulation.lean#L148) eliminate the intermediate product allowance. There is no matrix-product instruction in `Code`.
- [`measure_spec`](../Delta/Accounting.lean#L53), [`finish_spec`](../Delta/Best.lean#L95) and [`array_spec`](../Delta/Accounting.lean#L99) cover the size scan, signed comparisons and the membership array. Static index choices and permutations are wiring in a finite tree. The theorem does not bound the size or generation time of that tree.

## 5. How the bounds close

| Paper | Lean entry point | Quantity controlled |
|---|---|---|
| §7, Lemma 10 | [`Bound` and `mass`](../Delta/Shift.lean#L14), [`profile`](../Delta/Elimination.lean#L100), [`approximation`](../Delta/Approximation.lean#L55), [`kernel`](../Delta/Kernel.lean#L125) | Total shifted column degree. A successful kernel basis is polynomial and spans the nullspace over the fraction field. |
| §8, Lemmas 11–12 | [`uniform_fast`](../Delta/Fast.lean#L45), [`Fast.uneven`](../Delta/Uneven.lean#L65), [`fixed_trial`](../Delta/Fast.lean#L64) | One split at the average degree reduces an uneven product to a uniform one. The recovery cost is summed over balanced levels. |
| §9 | [`Seed.prepare`](../Delta/Prepare.lean#L84), [`SplitField.simulate`](../Delta/Cover.lean#L81) | Label availability and a bounded list of component answers. Arithmetic and zero tests are simulated over the original field. |
| §10, Algorithm 4 | [`Exhaustive.tree`](../Delta/Exhaustive.lean#L123), [`compile`](../Delta/Compile.lean#L70) | If the measured size already pays for testing every subset, a second finite tree handles unbounded weights. The recovery branch only needs the [fixed cutoff](../Delta/Exhaustive.lean#L36). |
| Theorem 1 | [`exact_nonempty`](../Delta/Amplify.lean#L79), [`Exact.probability`](../Delta/Confidence.lean#L35), [`cost_bound`](../Delta/Exponent.lean#L68) | Disjoint blocks of fair bits give amplification. The deterministic bound holds even on the unsuccessful tapes. |

For the precise audited set, see [`Audit.lean`](../Audit.lean). The [declaration index](../verification/declarations.csv) identifies these 19 statements and proof terms in the corresponding export.
