# A guide to the Lean proof

[Main theorem](../NR53/Main.lean#L32) · [Verification](../VERIFICATION.md) · [日本語](../README.ja.md)

The program has two nested tasks. Across digits it improves the precision of the costs while preserving an optimality certificate for a perturbed problem. Within one digit it removes the remaining singletons while preserving a lower bound. The main efficiency question is how much of the current basis must be reconstructed after each change.

## Two copies turn partial solutions into bases

Let $H=\min(r,n)$ and $U=\max_i |w_i|$ for positive dimensions. [Compression](../NR53/Compress.lean) preserves every linear relation among columns using $H$ rows. The construction retains dependent pairs. A feasible set in the original instance need not span these rows.

[Place two copies](../NR53/Completion.lean) in disjoint row blocks and add a pair for each coordinate, joining its two copies. For any feasible set, choose it on both sides and complete it with joining pairs. Conversely, a parity basis in the enlarged problem selects a feasible set on each side. Every such basis has $H$ pairs. Give a copied pair cost $U-w_i$ and a joining pair cost $U$. With $J_1,J_2$ denoting the selections on the two sides, the basis costs

$$
HU-w(J_1)-w(J_2).
$$

If the original optimum is $B$, every basis costs at least $HU-2B$. A completion of an optimal selection attains this lower bound. Equality forces **each** side to be optimal. See [`cost_formula`, `lifted_minimum` and `Cheapest.decode`](../NR53/Reduction.lean). The [joining pairs alone](../NR53/Setup.lean) supply an initial basis even for a rank-deficient input.

## Why a digit may end with marks

The algorithm multiplies the costs by $H+1$ and processes their binary digits from the top. Given the current cost prefix $c_i$ and a mark $z_i\in\{0,1\}$, the working cost is $4c_i-4z_i$. The preceding digit passed on a certificate for this **working** cost. For a new bit $b_i$, the new nominal cost differs from twice the old working cost by

$$
4(2c_i+b_i)-2(4c_i-4z_i)=4b_i+8z_i\in[0,12].
$$

The bounded change allows the next search to start with the previous certificate. [`digit_gap`](../NR53/Digits.lean) and [`Phase.next_gap`](../NR53/Transition.lean) make this step explicit. During a digit, [observing pairs](../NR53/Observe.lean) aligns their marks with the current basis while preserving the lower bound. The [prefix estimate](../NR53/Prefix.lean) controls cumulative movement and mark changes before termination has been established.

At the end, marks can reduce the cost of any basis by at most $4H$, while distinct unperturbed basis costs differ by at least $4(H+1)$. The [rounding argument](../NR53/Reduction.lean) therefore recovers an exact optimum. The [last projection](../NR53/TieLabDigitsResult.lean) reads the original answer from the left copy.

## Which changes can be postponed?

The search [branches](../NR53/TieLabLaneTick.lean) according to the number $t$ of residual singletons and the current state. During the middle range $u^5\le t\le u^8$, it can represent selected subtrees by virtual leaves and defer work on their interiors. A period then needs a way of returning **all** those leaves to one real basis and one consistent dictionary, preserving the exposed pair memberships and the remaining singletons.

The two halves of that argument meet at a common data object. [`Archived.restore`](../NR53/WideLabDischargeResult.lean) proves that the restored data satisfy the required conditions and dimension bounds. [`RestoreRun.paid`](../NR53/WideLabParcelPaid.lean) pays for constructing them. [`Quiet.solved`](../NR53/LapwingCartSolved.lean) supplies the middle-range program used by [the outer solver](../NR53/TieLabOutputExplicit.lean). The [termination proof](../NR53/TieLabWalkEnd.lean) ensures that the allowed iterations exhaust the singletons. The [cost proof](../NR53/TieLabWalkCharge.lean) also pays for tests after the work has finished.

## The exponent

The Lean proof chooses an [integer scale](../NR53/TieLabDigitSizes.lean) $u$ so that $M=u^{12}$ is within a fixed factor of the positive row scale for a digit. Write $N$ for the width bound and $\delta=\min(\varepsilon,1/2)$. Suppress constants, logarithms and the common factor $N M^\delta$. The following products explain the choice of exponents. They summarize the amortized estimates, so a quantity in the third column may bound total progress across several stages.

| Work charged | Unit scale | Aggregate scale | Product |
| --- | --- | --- | --- |
| Upper range | $u^{16}$ | $u^4$ | $u^{20}$ |
| Ordinary restoration and pivoting in the middle range | $u^{14}$ | $u^6$ | $u^{20}$ |
| Restoring all virtual leaves together | $u^{15}$ | $u^5$ | $u^{20}$ |
| Lower range | $u^{15}$ | $u^5$ | $u^{20}$ |

For example, the full restoration costs on the scale of $N M^{5/4+\delta}$ per period, and there are at most $M^{5/12}$ periods up to logarithmic factors. Thus $5/4+5/12=5/3$. The proof separately bounds [retries](../NR53/TieLabGuardCertificate.lean), [middle-range search](../NR53/TieLabMeterSearch.lean), [periods and repricing](../NR53/TieLabMeterPrice.lean), and [the combined charge](../NR53/TieLabSaveTotal.lean).

[The cost for a digit](../NR53/TieLabDigitTotal.lean) returns to the original dimensions. The [digit count](../NR53/Allowance.lean) is at most $5L(n+r)L(W)$, where $L(x)=\lfloor\log_2(x+2)\rfloor$. This is where the sole logarithmic factor in the weight bound enters. [Materialization](../NR53/TieLabOutputEstimate.lean) and [the initial permutation](../NR53/TieLabPairRun.lean) are included.

## The cost model

[`Code`](../NR53/Machine.lean) is a typed first-order language. It charges scalar arithmetic, zero tests and comparisons, index operations and individual reads and writes. Arrays have defaults and persistent updates. Reading an array of arrays supplies a handle. Accessing an inner element requires a further read. Composite operations such as [matrix multiplication](../NR53/FastProduct.lean) and [elimination](../NR53/FastElimination.lean) have their own proofs from these operations.

[`Flow.run`](../NR53/DelayFlow.lean) returns a value, a step count, a reserve for future reads and a validity condition. The [audit](../NR53/InitLabReadAudit.lean) follows the branches and iterations taken. A [local lookup](../NR53/OperationAudit.lean) is backed by primitive instructions. [`weighted_parity_execution`](../NR53/Main.lean) also exposes the exact total $a+s+8+m(q+4)$, where $a$ is the input permutation cost, $s$ the search cost, $q$ the final read surcharge and $m$ the number of output cells written.

There is no instruction for arbitrary vector comparison or assigning a cost to an arbitrary Lean function. [ProofTrace.lean](../ProofTrace.lean) matches 531 references to selected integer operations and wrappers against [a usage table](IntegerUses.tsv). The reference identities are checked mechanically. The explanations in the last two columns are a source review. No general theorem rules out integer packing for every program expressible in the language.

## Additional notes in Japanese

The labels W, D, P and X in the source comments and Japanese notes refer to the fourth edition of the original proof notes. The links below use the Lean files directly.

- [Specification and output cost](Specification.ja.md)
- [Execution and delayed reads](Execution.ja.md)
- [The transitions between digits](Digits.ja.md)
- [Simultaneous restoration](Restoration.ja.md)
- [Detailed cost accounting](Bounds.ja.md)
