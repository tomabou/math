# From optimization to arithmetic cost and bit length

[Theorem](../WLMI.lean) · [Paper](../paper/main.pdf) · [Audit](audit.md) · [日本語の証明案内](../GUIDE.md)

The joint theorem in version 2 is [`WLMI.uniform_rational`](../WLMI.lean). Write $N=\max(1,n)$ and $R=\max(1,r)$. The proof chooses a compiler $p$ and constants $C,d,D,M,e$ before the dimensions, field, matrices, weights or random tape are chosen.

* For matrices over any field and arbitrary real weights, [`WLMI.run`](../WLMI/ReportRun.lean) returns three optimal answers on every tape. Its cost is at most $DNR^3$. Its expectation over independent fair bits is at most $CNR\sqrt R\lceil\log_2(2R)\rceil^d$.
* When the field is $\mathbb Q$ and the weights are rational, the same run also satisfies [`History.BinaryRun`](../WLMI/History/BinaryRun.lean) with bound $Ms^e$ for the explicit binary input length $s$. This includes every tape, even if all randomized trials fail.

Sections 1–5 follow the optimization argument and the arithmetic clock. Section 6 follows the intermediate numbers through the same execution.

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

The input field can be finite, infinite or of unknown characteristic. The [trial program](../WLMI/Trials/Single.lean) tries three ways to obtain the auxiliary scalars used by the fast routine. It can form values by doubling, mix entries of the input, or [simulate computation modulo a sampled polynomial](../WLMI/Extension/RollTrial.lean). To choose the companion coefficients the program tests whether $1+1=0$ in the input field. The characteristic is never supplied as input. All three routes have time limits and use the same original-field verifier.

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

The [generator](../WLMI/Language/SetupRun.lean) receives the dimensions and constructs a fair-bit layout and an [instruction tree](../WLMI/Language/Skeleton.lean). It has no field or weight inputs. The cost of its loops and both children of each binary recursion enters the final bound. [`Setup.prepared_sourced`](../WLMI/ThreadBits/PreparedSource.lean) fixes the generator together with the products it will emit. Its [construction cost](../WLMI/Prepared.lean) is bounded by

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

Finally, arbitrary Lean universes are handled by [restricting the inputs in the proof](../WLMI/Transfer/FiniteScalars.lean) to a copy of the subfield generated by their finitely many entries. [Transport](../WLMI/Transfer/MoveRun.lean) preserves the run along the field embedding. No subfield is computed by the program. [`solution`](../WLMI/FullRun.lean) and [`report_run`](../WLMI/ReportRun.lean) give the arithmetic estimates used by [`WLMI.uniform_trace`](../WLMI.lean). The joint theorem `WLMI.uniform_rational` packages the binary bounds from that trace, and `WLMI.uniform` projects out the arithmetic guarantees.

## 6. Rational entries and rational weights in version 2

The [squaring example](../tests/RationalCases.lean) uses $1+4m$ ticks to compute $2^{2^m}$. Its result has $2^m+1$ binary digits. Even exact arithmetic and a hard timeout leave room for this kind of growth. The proof for the chosen compiler controls which numbers can be multiplied or inverted, including during unsuccessful searches.

### What the theorem measures

For $a/b$ in lowest terms with $b>0$, let $L(a/b)$ count the binary digits of $|a|$ and $b$, with one digit for zero. The [input length](../WLMI/History/Inputs.lean) is

$$
s=1+r+n+\sum_{i,j}\bigl(L(A_{ij})+L(B_{ij})\bigr)+\sum_j L(w_j).
$$

The row and column markers cover empty dimensions as well. Counting signs and delimiters in the explicit encoding changes the length by at most a constant factor. The compiler receives only $r,n$. The [rational input](../WLMI/WeightBits/Policy.lean) uses the usual embedding of the weights into the reals. The program never tests for rationality.

The [setup records](../WLMI/WeightBits/SetupBits.lean) measure both the input and the output of a primitive. The [parameters](../WLMI/WeightBits/SetupValues.lean) include array dimensions in the random source, literal indices, loop counts and time limits in the generated code. In the body, [`History.observe`](../WLMI/History/Interpreter.lean) records a primitive on its final paid tick. A two-tick inverse leaves no event if interrupted after one tick. If the next instruction times out, the completed inverse remains in the record. Erasing the observations recovers the original interruptible execution.

[`BinaryRun.at_event` and `BinaryRun.returned`](../WLMI/History/Numerals.lean) bound each number inside the arguments and results of completed primitives and the final body value. This includes entries reached through pairs, arrays, stacks, options and sums. For rationals the bound covers $L(a/b)+1$, including the sign. Every real value in this trace has a rational representation with the same digit bound. Signed integers and natural numbers have their own binary length bounds.

### From a local estimate to a polynomial

For one tape let $t$ be the measured cost and $k$ be [`History.localBits`](../WLMI/History/Binary.lean). The [local charges](../WLMI/History/Nonlinear.lean) measure setup literals, a smaller operand of each multiplication and the argument of each inversion. For a rational the magnitude used here is $\max(|a|,b)$. The proof uses these measurements only for analysis.

The [trace bound](../WLMI/History/Bounds.lean) gives an exponent $j$ for setup and an exponent $h$ for the entire execution, where

$$
j=s+k+t(k+2),\qquad h=j+s+t(j+2).
$$

An exponent $h$ permits magnitudes up to $2^h$, or at most $h+1$ binary digits per unsigned integer. Together the setup and body produce at most $t$ records. [`WLMI.uniform_trace`](../WLMI.lean) bounds the sum of the setup peak lengths and one selected scalar encoding per body event by $t(2h+3)$. The selection can take the [widest scalar](../WLMI/History/Numerals.lean) at each event. This sum counts one scalar at a time even when a command passes a shared array handle. The individual bounds cover every array element.

Since $t\le Ds^4$, a polynomial bound on $k$ suffices. For example, if $k\le U s^v$, [`History.bound_power`](../WLMI/History/Polynomial.lean) gives $h\le(D+2)^2(U+3)s^{v+9}$. The following steps establish the needed bounds for the generated program.

### Which numbers can reach an instruction?

1. **Sampled scalars.** Doubling gives binary place values over the rationals. In the mixed method the [adjustment](../WLMI/Extension/Separation.lean) replaces a base in $\{0,1,-1\}$ by $2$. The [resulting powers](../WLMI/Extension/BinaryWords.lean) distinguish all binary words. In the third method the [coefficient map](../WLMI/Extension/Seal.lean) preserves the finite-field counting argument and makes every sampled polynomial [Eisenstein over the rationals](../WLMI/Extension/Eisenstein.lean). [All three methods](../WLMI/Extension/AllTapes.lean) supply valid alphabets on every rational tape.
2. **Retained matrices.** A change of chart can rescale all maximal minors at once. [Tracking their common scale](../WLMI/Height/Lineage.lean) avoids compounding a fresh degree bound at each change. An [expression](../WLMI/FieldHeight/Expressions.lean) has cost zero at $0,1$ and cost one at an input entry. Negation preserves cost, addition takes one plus the larger cost and multiplication adds costs. If $D_0$ clears the input matrices, $D_0^m$ clears expressions of cost at most $m$. The [three paths](../WLMI/FieldHeight/Paths.lean) represent retained entries by quotients of such expressions, including the extension coordinates. The [resulting exponent](../WLMI/FieldHeight/Retained.lean) is at most $1390(578+4\beta)^5 s^6$ for a call in the ordinary range. Here $\beta=201(N_0+300000)$ depends on the fixed product threshold $N_0$.
3. **Temporary values.** [Ordered pivots](../WLMI/PivotBits/Actual.lean), [pending updates](../WLMI/PivotBits/Delayed.lean), [coefficient validation](../WLMI/FormulaBits/Validation.lean) and [products](../WLMI/ProductBits/Products.lean) have separate estimates. The degree-six bound above applies only to retained entries. These estimates cover values computed before a check rejects an update or formula.
4. **Weights and indices.** An adaptive sequence of affine updates can use [one common denominator](../WLMI/WeightBits/Trace.lean). The [fitter](../WLMI/ThreadBits/FitCompiler.lean) tracks factors in real products and reciprocal arguments. The [compiler estimate](../WLMI/SetupHeight/Prepared.lean) controls setup arithmetic and the numbers in generated instructions. The index calculations inside the product search also need bounds during execution.

### The products the compiler actually selects

A catalog entry supplies two orientations of a thin product. [`NumberHeight.Tame.executed`](../WLMI/NumberHeight/Compiled.lean) transfers the estimates for expressions in the formula search to the generated instructions. A loop carries a bound on its state and an allowed increment per iteration. In an accumulating product the bound uses a factor independent of the accumulator. The estimate covers every slot assignment, including unsuccessful searches. A [separate trace](../WLMI/ColorHeight/Products.lean) controls the real operands used in generating products.

[`Indexing.search`](../WLMI/NumberHeight/Formula.lean) covers the search, [`Indexing.products`](../WLMI/NumberHeight/Programs.lean) covers both product orientations and [`Indexing.supply`](../WLMI/NumberHeight/Supply.lean) applies the estimates to the catalog identified by the compiler. Given a polynomial input bound for these calls, the result supplies one polynomial for their internal operations across all admissible sizes.

### Digit passes and adaptive selection

The digit routines update prices at successive scales. The [three bounds](../WLMI/ColorHeight/ClockAll.lean) apply to every tape. The same estimates serve both [direct arithmetic](../WLMI/ThreadBits/RuntimeDirect.lean) and [arithmetic in extension coordinates](../WLMI/ThreadBits/RuntimeField.lean).

* **Dense tables.** Across [successive digits](../WLMI/ColorHeight/GuardShared.lean) the first table follows a single pivot history. Each column of the second table is zero or a coordinate vector. During [normalization](../WLMI/ColorHeight/GuardNormal.lean) every nonzero column reappears among the selected columns. Even for a singular selected minor $M_0$, the identity $M_0 B M_0=M_0$ and the pivot conditions on $B M_0$ preserve the column property.
* **Compact factored tables.** The [warm start](../WLMI/ColorHeight/GuardWarm.lean) uses a clock for the actual code. Enlarging a shape allowance can change the declared cost of a product while leaving the instructions unchanged. This lets the proof use the actual dimensions in the estimate.
* **Large aspect ratios.** [`EpochChecks.MenuReady.run`](../WLMI/ThreadBits/EpochMenu.lean) covers the actual choice and execution of products in an epoch. For price growth there is a direct count. Each search step can log at most one token, [replaying a token](../WLMI/ColorHeight/TimeStack.lean) can push at most one item and [undoing an item](../WLMI/ColorHeight/TimeUndo.lean) increases any affected price by at most one. With $n$ local pairs and width $k$, a [menu call](../WLMI/ColorHeight/TimeEpoch.lean) increases each entry in the second price row by at most $(6n+1)(2k+4)^2(3n+1)$. It preserves the first row and the cost vector. The [outer loop](../WLMI/ColorHeight/GuardRound.lean) carries the saved-state invariant across calls.

The order of these estimates matters. [`stockFee_poly`](../WLMI/ColorHeight/EnvelopeMenu.lean) first bounds the inputs to the catalog calls. Applying `Indexing.supply` at that bound gives the allowance for the products themselves. Then `totalFee_poly` includes that allowance in the polynomial for all three solvers. [`Digits.uniform`](../WLMI/ColorHeight/AllTerms.lean) and [`Sourced.closed`](../WLMI/NumberHeight/Whole.lean) combine the estimates.

### From the recursion to every tape

The proof traverses the [three dense levels](../WLMI/ThreadBits/Tower.lean), [conversion from factored to dense matrices](../WLMI/ThreadBits/NearRun.lean) and [up to 100 reductions](../WLMI/ThreadBits/LongRun.lean). Each child uses bounds relative to the original matrices. The estimates apply to [both padded objectives](../WLMI/FieldHeight/Invoked.lean), including saved outer states. For the third sampling method [`GateBits.actual`](../WLMI/SetupHeight/GateMachine.lean) relates extension operations to recorded rational operations and [`roll_ready`](../WLMI/SetupHeight/GateRoll.lean) handles the time limit.

[`ClosedBound.candidates`](../WLMI/ThreadBits/RuntimeCandidates.lean) proves the bound for the three time-limited candidates. [Verification](../WLMI/SetupHeight/ReviewBound.lean) covers arbitrary proposals, including repeated labels. [Retries and fallback](../WLMI/SetupHeight/Retry.lean) retain the original input. The [deterministic](../WLMI/SetupHeight/Simple.lean) and [very wide](../WLMI/WideBits/Trial.lean) branches have their own estimates. For $0<n<r$ the [row reduction](../WLMI/SetupHeight/TallFinish.lean) sends at most [$24s^3$ bits](../WLMI/SetupHeight/TallConnect.lean) to the square solver.

[`Sourced.polynomial`](../WLMI/NumberHeight/Whole.lean) gives the full trace bound. The [total-size lemma](../WLMI/History/Total.lean) and [conversion to digits](../WLMI/History/BinaryRun.lean) give a polynomial in $s$ alone for both the peak and the scalar sum. No success condition or operand hypothesis remains in [`WLMI.uniform_rational`](../WLMI.lean).

The Lean time estimates count arithmetic and machine operations. The [last step of Section 11](../paper/binary.tex) uses the digit bounds to account for binary arithmetic, reduction of fractions and memory access on a multitape Turing machine. The paper proves polynomial worst-case bit time by this simulation. The simulation itself lies outside the Lean formalization.
