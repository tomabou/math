# Reading the formal proof from the main theorem

The endpoint is [`SEDC.shortest_even_directed_cycle`](../SEDC.lean). Start with the quantifiers. The program and the exponent precede both the graph order and the adjacency matrix. An existential choice inside an argument about polynomials may be used to prove that a search succeeds. It cannot be supplied as input to this program.

## 1. Read the statement before the construction

| Object | Definition | Meaning |
|---|---|---|
| Graph | [Graph.lean](../SEDC/Graph.lean) | `Fin n → Fin n → Bool`, with row equal to source and column equal to target |
| Answer | [GraphRecovery.lean](../SEDC/GraphRecovery.lean) | `Solves G H` requires absence and an empty matrix, or exactly the edges of a minimum even one-orbit permutation |
| Vertex lists | [GraphSequence.lean](../SEDC/GraphSequence.lean) | `CycleList` requires length at least two, even length, no repeated vertices, every successor arc and the closing arc |
| Input | [GraphAlgorithm.lean](../SEDC/GraphAlgorithm.lean) | `graphInput` is the order and the nested array of flags, with dense length `graphInputBits` |
| Program | [Model/Syntax.lean](../../weighted-edmonds/WeightedEdmonds/Model/Syntax.lean) | Scalar and index operations, pairing, sequencing, conditional, tabulation and bounded iteration |
| Run | [Model/Trace.lean](../../weighted-edmonds/WeightedEdmonds/Model/Trace.lean) | `Cost.Trace.execute` returns the output and chronological events of the same run |
| Sizes | [Model/BitLengths.lean](../../weighted-edmonds/WeightedEdmonds/Model/BitLengths.lean) | `scalarBits` takes the largest bit length of a numerical component, including array lengths |

The main theorem equates the all-zero output with absence of a `CycleList` and compares the operation and bit bound with a power of the dense input length. The downstream [audit](../checks/Audit.lean) spells out the entire correctness predicate in vertex-list language. The lemma [`CycleList.same_edges_iff`](../SEDC/GraphSequence.lean) proves that two valid lists encode the same edges exactly when they differ by cyclic rotation. It also checks the actual proof dependencies and the separation of execution from the graph objective.

## 2. Reduce the required program to one length routine

The root proof specializes [`wide_length`](../SEDC/Algorithm.lean) to [`binarySpec`](../SEDC/GraphAlgorithm.lean), the rational-function realization over the binary field. One fixed width suffices for a charged length routine on every sufficiently large graph. The rest of the proof turns that routine into a single program over the rationals for every input.

- [GraphPadding.lean](../SEDC/GraphPadding.lean) proves length preservation after adjoining isolated vertices and capping at the original sentinel.
- [GraphRecovery.lean](../SEDC/GraphRecovery.lean) proves that one sweep of deletion tests preserves the optimum and leaves exactly one shortest cycle, or no edges.
- [GraphCost.lean](../SEDC/GraphCost.lean) charges the array construction, padding, clearing and sweep. Each call to the length routine is a subprogram of the same program.
- [GraphSimulation.lean](../SEDC/GraphSimulation.lean) compiles coefficient arithmetic over `ZMod 2` into rational operations. `compile_simulates` is proved by induction on the syntax. It covers loops and arrays and bounds both time and intermediate sizes.

## 3. Produce the length routine

[`wide_length`](../SEDC/Algorithm.lean) constructs this length routine. The graph supplies the weights, while the polynomial depends only on the dimension. The program forms the weights from individual adjacency entries in [GraphWeightCost.lean](../SEDC/GraphWeightCost.lean). The following proofs identify the result of the algebraic computation.

| Claim | Source |
|---|---|
| Odd sign is equivalent to the presence of an odd number of even cycle factors. An allowed odd permutation has an allowed even factor. | [Graph.lean](../SEDC/Graph.lean) |
| The two-entry finite difference marks two rows in the determinant. Counting inversions yields `H_self` in characteristic two. | [ParityDefs.lean](../SEDC/ParityDefs.lean), [Parity.lean](../SEDC/Parity.lean) |
| The two independent variable blocks and the polynomial `F` have concrete finite indices. | [Encoding.lean](../SEDC/Encoding.lean) |
| A diagonal label costs zero, an allowed moved label costs one, and all other labels have sentinel cost. | [GraphWeight.lean](../SEDC/GraphWeight.lean) |
| No cheapest admissible monomial is lost. `F_ne` covers every order at least two, and `min_eq_length` includes the absence case. | [Valuation.lean](../SEDC/Valuation.lean) |

[`Solver.Data.minimize`](../SEDC/Solver.lean) discharges the binary-scaling protocol through [`UCost.RCost.Protocol.execute`](../../weighted-edmonds/WeightedEdmonds/Algorithm/Binary.lean). The protocol uses one charged initial state, a charged step for each digit, a cut to the base precision, and a size bound that applies to every state.

## 4. Check the three polynomial-specific obligations

### Exact relations at every weight

[Jacobi.lean](../SEDC/Jacobi.lean) proves the complementary-minor identity over arbitrary commutative rings of characteristic two. [Chart.lean](../SEDC/Chart.lean) and [Restriction.lean](../SEDC/Restriction.lean) give the small common matrix and collect the coefficients of the four factors. [Translated.lean](../SEDC/Translated.lean) applies the identity to a scaled translation.

[ChartDegree.lean](../SEDC/ChartDegree.lean) bounds the parameter degrees. [ChartCount.lean](../SEDC/ChartCount.lean) proves the squarefree count with the existing orbit bound at degree four. [Equations.lean](../SEDC/Equations.lean) fixes homogeneous primitive integral relations at arity 128. Their reductions remain nonzero. [ExactLift.lean](../SEDC/ExactLift.lean) extends the identities across the singular set and verifies the exact-lift hypothesis of the existing [`WSlope.Global.canonical_centers`](../../weighted-edmonds/WeightedEdmonds/Local/Parametrization.lean).

### Presentations for the common-center search

[Presentation.lean](../SEDC/Presentation.lean) handles a block after partial specialization. A zero block has a zero presentation. A nonzero block can be translated to a point where the inner matrix is invertible. Undoing the translation uses scalar linear combinations. The uniform coefficient count and degree bound survive.

[Search.lean](../SEDC/Search.lean) supplies these presentations to [`WeightedCube.Carrier.Plan.Assignment.Partition.requested`](../../weighted-edmonds/WeightedEdmonds/Search/Requests.lean) and applies [`UValueSearch.chooseSetting`](../../weighted-edmonds/WeightedEdmonds/Search/Selection.lean). The point is computed from the current evaluator and bounded tests. [Mixed minors](../../weighted-edmonds/WeightedEdmonds/Search/Cover.lean) suffice to obtain a simultaneous comparison without reading an unknown polynomial list. [`Fast.Reserve`](../../weighted-edmonds/WeightedEdmonds/Search/Panels.lean) keeps order and rank certificates for the relevant precisions. The leading layer is found separately by the [singleton probes](../../weighted-edmonds/WeightedEdmonds/Search/Guards.lean). The proof may refer to the exact polynomial and the successful free sets. Neither is an extra numerical input.

### A charged starting state

[Normalized.lean](../SEDC/Normalized.lean) introduces the polynomial on an independent marked matrix and inverse matrix. [Frame.lean](../SEDC/Frame.lean) connects it to the true starting table and bounds the degree of its regularity conditions. [Initial.lean](../SEDC/Initial.lean) proves that bounded-support probes and lines recover the generic orders. [InitialCost.lean](../SEDC/InitialCost.lean) and [InitialCostStart.lean](../SEDC/InitialCostStart.lean) implement the probes, greedy fixing and final invertibility test. [`bootstrap`](../SEDC/Algorithm.lean) builds the first numerical state.

## 5. Check that the operations are charged

- [Compute.lean](../SEDC/Compute.lean) and [ComputeNormalized.lean](../SEDC/ComputeNormalized.lean) reduce evaluations to scalar computations on matrices. [ComputeDegree.lean](../SEDC/ComputeDegree.lean) gives the individual degree bounds for interpolation.
- [ComputeBound.lean](../SEDC/ComputeBound.lean) bounds every stored layer after translation of a polynomial with binary coefficients. [ComputeHeight.lean](../SEDC/ComputeHeight.lean) transfers these bounds to the entire state. [ComputeReload.lean](../SEDC/ComputeReload.lean) supplies a new evaluator from a stored state. Its `uniformHeight` proof controls all partial moves on every interpolation line. The coefficient-support expansion used in the height proof is never executed. The library calls the evaluator interface `UFast.Oracle`. Its defining proposition requires a charged computation of each evaluation. The proof `Compute.oracle` constructs it from stored data via `current_value`.
- The sibling project implements [matrix products](../../weighted-edmonds/WeightedEdmonds/Model/Matrix.lean), [determinants and inverses](../../weighted-edmonds/WeightedEdmonds/Model/Determinant.lean), [rational-function arithmetic](../../weighted-edmonds/WeightedEdmonds/Model/Realization.lean) and [digit and cut updates](../../weighted-edmonds/WeightedEdmonds/Algorithm/Resolver.lean).
- The public theorem ties interpreter time to event count for every auxiliary scalar size function. The bound applies to the arguments and results in the actual event list. The [audit](../checks/Audit.lean) also checks the syntax and the absence of a solution oracle in the interpreter.

For build and replay commands see [Verification.md](Verification.md).
