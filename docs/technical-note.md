# From the optimization problem to the clock

[Theorem](../WLMI.lean) · [Paper](../paper/main.pdf) · [Audit](audit.md) · [日本語の証明案内](../GUIDE.md)

The proof has two tasks. It must show that the algorithm solves a combinatorial optimization problem over every admissible input. It must also exhibit a single program whose measured execution has the claimed time bounds. This note follows their point of contact in [`WLMI.run`](../WLMI/ReportRun.lean).

## 1. What the program must establish

Write $A_e,B_e$ for the two columns with label $e$. The predicates [`Common` and `Basis`](../WLMI/Spec.lean) refer to the original columns. For $|S|=r$ the equivalence `basis_iff` follows by enumerating $S$ and applying the determinant criterion for linear independence to both square matrices. A simultaneous permutation of the columns leaves the nonvanishing test unchanged.

The [output predicate](../WLMI/Readout.lean) has three components. Two weighted objectives suffice to compute them. For a weight vector $w$, set

$$
H=1+\max(\{0\}\cup\{w_e:e\in E\})+\max(\{0\}\cup\{-w_e:e\in E\}),\qquad
\Delta=(2r+1)H.
$$

Every common independent set has size at most $r$, so any two scores differ by at most $2rH$. With $w'_e=w_e+\Delta$, a gain of one element outweighs the largest possible loss in score. On sets of the same size the added terms cancel. [`Dummy.largest`](../WLMI/Trials/BonusCode.lean) therefore converts a free optimum for $w'$ into a maximum-cardinality optimum with ties broken by $w$. Its size decides whether a common basis exists. The free optimum for $w$ supplies the third answer. The [paired trial](../WLMI/Trials/SharedGoals.lean) shares the dummy columns but uses independent randomness for the two objectives conditional on those columns.

### Why an accepted certificate suffices

After a change of row coordinates, consider real prices $p_i,q_j$ satisfying

$$
w_e\le p_i+q_j\quad\text{whenever }A_{ie}B_{je}\ne0,
\qquad \min_i p_i+\min_j q_j\ge0.
$$

For positive $r$, these give an upper bound on the free objective. Each independent set admits an injection into row indices on its nonzero support, separately in each representation. This is [`Indep.support`](../WLMI/Spec.lean). Indeed, every subset of the selected columns must touch at least as many rows as its size, by linear independence. Apply Hall's theorem on each side. Sum the inequalities for the matched pairs of rows. Pair the unused rows arbitrarily across the two matrices. Each additional price sum is nonnegative, so the full sum $\sum_i p_i+\sum_j q_j$ dominates the score. Equality with the proposed score certifies optimality.

The formal [price bound](../WLMI/Trials/BonusCode.lean) uses the same argument with prices shifted by their minima. [`screen_safe`](../WLMI/Trials/Screen.lean) checks proposals over the input field. Bad random choices can affect the chance of obtaining a certificate. They cannot justify accepting an incorrect solution.

## 2. Why the number of columns matters

[`StageDimensions`](../WLMI/Generator/StageDimensions.lean) and [`StageSizes`](../WLMI/Generator/StageSizes.lean) generate the branches from the dimensions alone.

| Shape | Argument |
|---|---|
| Either dimension zero | [Return the empty set](../WLMI/Reduction/BlankInput.lean) and report a basis precisely for zero rows. |
| $0<n<r$ | [Reduce in row blocks](../WLMI/Reduction/TallRate.lean) to an $n$-row representation preserving column independence. |
| $0<r\le n\le r^6$ | [Compare the deterministic cost with a dimension-dependent threshold](../WLMI/Trials/Universal.lean). Use the fast trial routine only where needed. |
| $0<r$ and $n>r^6$ | [Process blocks](../WLMI/Reduction/Wide.lean), solve a restriction, then [test the lifted certificate](../WLMI/Reduction/Gate.lean) against all columns. |

For the wide branch, set $t_e=A_e\otimes B_e$. Every test of whether two transformed rows both have nonzero entries at $e$ can be expressed as the nonvanishing of a linear form on $t_e$. Process columns conceptually by descending priority, breaking weight ties by index. Mark each tensor lying outside the span of higher-priority tensors. The marked tensors are independent, so there are at most $r^2$. If a linear form is nonzero on some column, its highest-priority such column must be marked. Consequently, retaining all marked columns preserves a witness of at least the required weight for every row-pair test. See [`core_size`, `core_covers` and `passes`](../WLMI/Reduction/Gate.lean).

This characterization is used in the proof. The program [aggregates masked groups](../WLMI/Reduction/Aggregate.lean) and [sorts locally](../WLMI/Reduction/Sort.lean). One fair bit flip changes a linear form by a nonzero amount if the mask includes a distinguished coordinate on which the form is nonzero. Pairing masks by this flip proves a miss probability of at most one half, even in characteristic two. See [`mask_zero`](../WLMI/Random/Shared.lean).

To see why local sorting does not introduce a factor of $\log n$, write $z=\lfloor\sqrt r\rfloor+1$. The chosen block width is $W=r^5 z^2\le4r^6$. Padding to $\lfloor n/W\rfloor+1$ blocks leaves at most $n+W\le5n$ processed positions. A sorting depth of $6\lceil\log_2(2r)\rceil$ suffices. The [proof of `wide_time`](../WLMI/Reduction/Wide.lean) also pays for the masked passes, deterministic solve on the restriction, and verification on the full input.

## 3. What happens in an ordinary trial

The input field can be finite, infinite or of unknown characteristic. The [trial program](../WLMI/Trials/Single.lean) tries three ways to obtain the auxiliary scalars used by the fast routine. It can form values by doubling, mix entries of the input, or [simulate computation modulo a sampled polynomial](../WLMI/Extension/RollTrial.lean). Only the analysis branches on characteristic. All three routes have time limits and use the same original-field verifier.

The fast routine uses several interacting constructions. The following guide separates their proof obligations.

| Proof obligation | Where to look |
|---|---|
| Lift selections from lower-dimensional subproblems while preserving the relevant minors | [Filtration](../WLMI/Pairs/Filtration.lean), [Bonds](../WLMI/Pairs/Bonds.lean), [BoardLift](../WLMI/Pairs/BoardLift.lean) |
| Bound recursion without a weight magnitude parameter | [Scales](../WLMI/Weights/Scales.lean), [quantiles](../WLMI/Weights/Quantile.lean), [error policy](../WLMI/Weights/Policy.lean), [local](../WLMI/Recursion/LocalTheorem.lean) and [outer](../WLMI/Recursion/LongSolve.lean) recursion |
| Update prices during a digit pass and locate exchange edges | [Warm pass](../WLMI/Scaling/WarmPass.lean), [layers](../WLMI/Scaling/LayerPhase.lean), [nonzero inner products](../WLMI/Distances/SketchPool.lean) |
| Pay for changes held back until a batch is ready | [Amortization](../WLMI/Delay/SparseAmortize.lean), [cycles](../WLMI/Delay/RapidCycle.lean), [scales](../WLMI/Delay/RapidScale.lean) |
| Charge resumed searches, including unused output and lookahead | [Trace](../WLMI/Flow/FlowTrace.lean), [epochs](../WLMI/Blocking/EpochPhase.lean), [total cost](../WLMI/Blocking/MenuAccount.lean) |
| Recover prices and check a candidate | [Repair](../WLMI/Recursion/RepairFactors.lean), [decoding](../WLMI/Trials/BorderOut.lean), [verification](../WLMI/Trials/Screen.lean) |

One useful progress measure uses $m$ pairs of endpoints. For each endpoint $e$, let $C_e$ be its equal-price class. Refining the classes cannot increase

$$
\Phi=\sum_e \lceil\log_2 |C_e|\rceil.
$$

If $2m\le2^J$, the potential lies between zero and $2mJ$. The quantile procedure uses this discrete progress to budget calls that may leave a small set of weight residuals above the current scale. The [level bounds](../WLMI/Weights/TiersStep.lean) control the number and cost of calls, while the error policy gives exactness at the outermost tolerance zero.

### Products and elimination are paid operations

[Finite integer bilinear identities](../WLMI/Algebra/Seed.lean) specialize to every field. [Padding](../WLMI/Algebra/Padding.lean), [recursive products](../WLMI/Algebra/MatrixTheorem.lean), and [elimination](../WLMI/Algebra/Sweep.lean) are implemented through the costed command language.

For thin products, [`JointFast`](../WLMI/Tensors/ProductInterface.lean) uses local dimensions $a,b,w$ with $a,b\le 2^J$, $w^{200}\le a^{93}$ and $w^2\le b$. The two inner dimensions $b$ and $w$ give the respective products of shapes $(a\times b)(b\times w)$ and $(a\times w)(w\times b)$. The budget is $J^D ab$ for sufficiently large $J$ and auxiliary sample length $\ell\ge 2J$. The correctness condition on the auxiliary alphabet is addressed inside the trial analysis.

The [construction](../WLMI/Circuits/CapsuleBound.lean), [coefficient test](../WLMI/Circuits/AuditValid.lean), [candidate search](../WLMI/Circuits/SlotSeal.lean), [address calculations](../WLMI/Products/IndexedCost.lean), and [powered execution](../WLMI/Products/PoweredCorrect.lean) lead to [`generated_products`](../WLMI/Products/SemiUniform.lean). The [catalog](../WLMI/Generator/StageGrant.lean) makes both orientations available to the dimension-dependent generator.

## 4. Turning success probabilities into two time bounds

For $r>0$, put $L=\lceil\log_2(2r)\rceil$. A trial with success probability at least $1/m$ fails $m$ independent times with probability at most $1/2$. The proof of [`amplify`](../WLMI/Random/Runtime.lean) does this by counting tapes with natural numbers. Thus $2mL$ trials leave probability at most $2^{-2L}\le 1/(2r)^2$ of falling back.

For the wide branch $m=2$. In a randomized ordinary trial a shared dummy configuration is favorable with probability at least $1/2$. Conditional on it, each of the two independent objectives succeeds with probability at least $1/(8q)$, where $q$ is the auxiliary prime degree. Hence [`both_success`](../WLMI/Trials/SharedGoals.lean) takes $m=2(8q)^2$. [`multipliers`](../WLMI/Trials/RetryBound.lean) bounds this by a constant times $L^2$.

After every failed attempt the program still has the original instance. The [deterministic algorithm](../WLMI/Fallback/Solver.lean) augments the common independent set one element at a time, retaining a best score among sizes reached so far. Its [cost](../WLMI/Fallback/SolverCost.lean) is at most $96000nr^3$ for positive dimensions. Therefore its expected contribution *on the fallback branch* is at most $24000nr$. [`cutoff_exact`](../WLMI/Random/Runtime.lean) accounts for both unsuccessful attempts and this last branch in the same execution.

## 5. One program, one cost

The [generator](../WLMI/Language/SetupRun.lean) receives the dimensions and constructs a fair-bit layout and an [instruction tree](../WLMI/Language/Skeleton.lean). It has no field or weight inputs. The cost of its loops and both children of each binary recursion enters the final bound. A proof of [`prepared`](../WLMI/Prepared.lean) supplies one generator with creation cost bounded by

$$
28\max(r,n)+15+Q\bigl(\lceil\log_2\max(r,n)\rceil+2\bigr)^k
$$

for positive dimensions. Here $Q=nr$ when $n\le r^6$, and $Q=1$ otherwise. In the latter case, a fixed power of the logarithm of $n$ is bounded by a constant times $n$. In the former case, the logarithm inside the power is bounded by a constant times $L$. [`setup_bound`](../WLMI/PreparationBound.lean) uses both facts and includes the zero cases via natural-number ceiling logarithms.

The [small-step clock](../WLMI/Language/Clock.lean) represents the next operation by a delayed continuation. Watching a computation of cost $t$ with a budget $b$ consumes exactly $3+3\min(t,b)$ units, before the two extra units for the outer alarm. An interrupted computation leaves its remaining continuation unevaluated. [`Twin.exact_cost`](../WLMI/Language/Direct.lean) relates the typed command to the direct interpreter through a bijection of tapes. It preserves both the answer and cost.

For any generator, input and tape the [cost identity](../WLMI/ReportRun.lean) and [expanded check](../Audit.lean) give the following ledger.

| Term | Charge |
|---|---|
| Generate code and tape layout | Second projection of `p.run (r,n)` |
| [Input copy](../WLMI/Ingest.lean) | $9+2r(5+4n)+4n$ |
| [Generate the tape](../WLMI/Random/DrawRun.lean) | Each fair bit and the cost of assembling the pairs and arrays |
| Pair input with tape | $1$ |
| [Interpret the tree](../WLMI/Language/InterpretTree.lean) | Number of steps in its costed evaluation, including internal timeouts |
| [Output](../WLMI/Readout.lean) | $9+3(1+n(4+6r))$ |

All bits in the fixed layout are charged even after an early success. The mathematical expectation takes a finite average over the tapes. Enumerating the sample space is solely an analysis of the clock.

Finally, arbitrary Lean universes are handled by [restricting the inputs in the proof](../WLMI/Transfer/FiniteScalars.lean) to a copy of the subfield generated by their finitely many entries. [Transport](../WLMI/Transfer/MoveRun.lean) preserves the run along the field embedding. No subfield is computed by the program. [`solution`](../WLMI/FullRun.lean) and [`report_run`](../WLMI/ReportRun.lean) combine with the generator and the numerical estimates in [`WLMI.uniform`](../WLMI.lean).
