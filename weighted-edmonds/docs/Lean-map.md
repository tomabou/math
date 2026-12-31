# From the paper to the Lean proof

Start with Theorem 1.1 in the [paper](../paper/main.pdf) and its [Lean statement](../WeightedEdmonds.lean#L20). The outer quantifier fixes the rank bound. The program and both exponents are chosen before the field, dimensions or entries are given. The two conjuncts concern that same program. In particular the rational bit bound cannot be met by switching to a different algorithm.

| Paper | Lean |
| --- | --- |
| Matrix order $n$, number of variables $m$ | `x.m`, `x.n` |
| Constant $A_0$, variable coefficients $A_i$, weights $w$ | `x.C`, `x.A`, `x.w` in [Raw](../WeightedEdmonds/Algorithm/Input.lean) |
| Zero determinant, degree $a$ | `none`, `some a` in [Degree](../WeightedEdmonds/Algorithm/Input.lean) |
| Degree by nonzero coefficients | [DegreeAudit.bySupport](../checks/Audit.lean#L174) |
| Operation count | `run.events.length` in [strong_degree](../WeightedEdmonds.lean) |
| Rational input length $L$ | [inputBits](../WeightedEdmonds/Model/BitLengths.lean) |

## Following the algorithm

The links are entry points into the proof. The lemmas in the paper and in the library are grouped differently.

| Sections | Question | Where to look |
| --- | --- | --- |
| 1–2 | Which coefficients can matter after a signed update? | [Pencils](../WeightedEdmonds/Scaling/Pencils.lean), [Updates](../WeightedEdmonds/Scaling/Updates.lean), [Precision](../WeightedEdmonds/Scaling/Precision.lean) |
| 3–4 | How do local observations determine the next table? | [Relations](../WeightedEdmonds/Local/Relations.lean), [Jets](../WeightedEdmonds/Local/Jets.lean), [Reconstruction](../WeightedEdmonds/Tables/Reconstruction.lean) |
| 5–6 | Which comparisons can the search make? | [Charts](../WeightedEdmonds/Search/Charts.lean), [Certificates](../WeightedEdmonds/Search/Certificates.lean), [Cover](../WeightedEdmonds/Search/Cover.lean) |
| 7–11 | Why do small sets of labels suffice? | [Translation](../WeightedEdmonds/Cube/Translation.lean), [Ramsey](../WeightedEdmonds/Valuation/Ramsey.lean), [Selection](../WeightedEdmonds/Cube/Selection.lean), [OpenMoves](../WeightedEdmonds/Cube/OpenMoves.lean) |
| 12–13 | How is the short-weight procedure implemented? | [Binary](../WeightedEdmonds/Algorithm/Binary.lean), [Resolver](../WeightedEdmonds/Algorithm/Resolver.lean), [Characteristic](../WeightedEdmonds/Algorithm/Characteristic.lean), [Realization](../WeightedEdmonds/Model/Realization.lean) |
| 14 | How is dependence on weight length removed? | [Reduction](../WeightedEdmonds/Compression/Reduction.lean), [Weights](../WeightedEdmonds/Compression/Weights.lean), [Recovery](../WeightedEdmonds/Algorithm/Recovery.lean), [Composition](../WeightedEdmonds/Algorithm/Composition.lean) |
| 15 | What happens in a single execution? | [Syntax](../WeightedEdmonds/Model/Syntax.lean), [Trace](../WeightedEdmonds/Model/Trace.lean), [BitLengths](../WeightedEdmonds/Model/BitLengths.lean) |

The paper describes the comparison argument with one point satisfying simultaneous conditions. The formal construction keeps a [pool of candidate points](../WeightedEdmonds/Search/Pool.lean) and uses mixed minors. Section 15 explains why those tests supply a point for the comparison argument. The program does not need an oracle for global identities.

## Beyond the main declaration

* [Audit](../checks/Audit.lean) relates the output to Mathlib's Laurent degree, the ordinary polynomial degree for nonnegative weights and a support maximum. It also tests operation counts and cancellation in small examples.
* [Witness](../checks/Witness.lean#L358) proves `Isolation.Expose.chronological` for the additional output in Theorem 14.1. The selected exponent has nonzero coefficient. Its coefficient value is not requested as output.
* The deduction for rectangular minors at the end of Section 14 is a mathematical corollary in the paper. It is outside the main Lean statement.
