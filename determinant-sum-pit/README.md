# Deterministic Identity Testing for Fixed Sums of Determinants with Bounded Coefficient Rank

**Kazuki Matoya** · Lean 4.28.0 · mathlib v4.28.0 · Project 0.1.0

[English paper](paper/main.pdf) · [English TeX](paper/main.tex) · [日本語論文](paper/main-ja.pdf) · [日本語 TeX](paper/main-ja.tex) · [Paper record](paper/RECORD.md) · [BibTeX](paper/citation.bib)

[Main theorem](DetSumPIT.lean#L48-L93) · [Verification](docs/Verification.md) · [Examples](scripts/Examples.lean) · [日本語](README.ja.md) · [論文と Lean の対応](docs/Lean-map-ja.md)

Two matrices can agree on $2^n-1$ principal minors and disagree on the last one. Given a fixed number of $n\times n$ matrices, can we find all linear relations among their principal-minor vectors without listing the $2^n$ entries of each?

[Corollary 6.1](paper/main.pdf#page=13) computes a basis of the relation space in deterministic polynomial time. It follows from an algorithm that tests cancellation among determinants for every choice of weights using the same evaluation points.

## Main theorem

**For every fixed pair of natural numbers $s,d$, one can decide in deterministic polynomial time over any field $K$ whether**

$$
\sum_{j=1}^s c_j\det\!\left(A_{j0}+\sum_{i=1}^n X_i A_{ji}\right)=0
\quad\text{in }K[X_1,\ldots,X_n],
\qquad \operatorname{rank} A_{ji}\le d \quad (i\ge 1).
$$

The weights and constant matrices are arbitrary. Each term may have a different order, at most $m$. An output of $1$ means a formal polynomial identity. The direct rational program also has polynomial intermediate bit lengths.

## Reading the paper

In the [three-variable example](paper/main.pdf#page=3), the two determinants agree at the origin and its three neighbors. From a new center, changing just one coordinate reveals their difference. Sections 2–4 turn this observation into a statement about the rank of an evaluation matrix. The [algorithm](paper/main.pdf#page=8) probes the original determinants. The [cost analysis](paper/main.pdf#page=9) includes unsuccessful probes, field extension arithmetic and rational intermediate values.

The paper gives a self-contained proof, including the common center theorem in [Appendix A](paper/main.pdf#page=13). The [verified Lean theorem](https://github.com/tomabou/math/blob/03a08dc173b9beb14ae26e0dd7b71c84de6d29e5/determinant-sum-pit/DetSumPIT.lean#L48-L93) covers the identity test, its cost and the rational bit bound. The [verification section](paper/main.pdf#page=18) distinguishes this theorem from the basis algorithm proved in the paper.

## Verify

Use a checkout of [tomabou/math](https://github.com/tomabou/math) with the sibling [edmonds-coefficient-rank](../edmonds-coefficient-rank/) directory present. With [elan](https://github.com/leanprover/elan), Git and Bash installed, run these commands from the repository root.

~~~sh
cd determinant-sum-pit
bash scripts/verify.sh --cache
~~~

A plain `lake build` builds the proof. The [verification script](scripts/verify.sh) also checks [examples](scripts/Examples.lean), [audits every local declaration](scripts/Audit.lean) for unexpected axioms and replays the local modules with `leanchecker`. The optional `--fresh` flag additionally replays the complete dependency graph from an empty kernel environment. See the [verification notes](docs/Verification.md).

## What the theorem says

[`BoundedRank.fixed_sum_pit`](DetSumPIT.lean) chooses two finite test families, a startup program, a pair of arithmetic programs and two natural-coefficient polynomials before the field, dimensions and input entries are supplied. The rank promise is used only for the answer. Time and size bounds hold on every input of the specified shape.

- [Input](PITShape.lean) — `Problem s m n K` holds a Boolean vector for the active row and column positions of each term and a dense array of weights and matrices. Use `PIT.full` to mark every position active. [Padding](PITPad.lean) copies the selected cells and fills the others at a proved cost.
- [Arbitrary field](PITField.lean) — `fieldCode` simulates the search over $K(t)$ by operating on coefficient arrays over $K$. This distinguishes identities from functions that vanish everywhere on a finite field.
- [Rationals](PITRational.lean) — `ratCode` operates directly over $\mathbb Q$. Its input contains no precision parameter. For every upper bound $H$ on the number of bits per input scalar, $B(m+n+H)$ bounds intermediate bit lengths. The theorem also instantiates $H$ at the [total number of bits in the scalar data](PITRational.lean). The bounds include the unreduced numerator and denominator and the remainders in rational reduction.
- [Accounting](../edmonds-coefficient-rank/ModelMachine.lean) — the interpreter of the closed language `Code` returns one `Outcome` with the answer, step count and peak scalar height. Arithmetic, comparisons, loop control, array construction and access to individual cells are charged. A common $T(m+n)$ covers [initialization](PITPlan.lean) and execution. Index bit lengths are bounded separately from scalar heights.

The existence theorem is for fixed $s,d$. The [common-center theorem](../edmonds-coefficient-rank/BDSearch.lean) supplies finite test lists that may depend on these parameters. The proof does not extract practical lists or a uniform time exponent for variable $s,d$. These are Lean specifications of costed pseudocode with a formal interpreter.

## Proof guide

| Question | Lean proof |
| --- | --- |
| Where is the formal identity related to evaluations? | [PITLine](PITLine.lean) proves the relation over an infinite field and the degree bounds along lines. |
| Why do small translations suffice? | [PITShift](PITShift.lean) uses a support-minimal row replacement. Its subsets give independent rows, so every replacement moves at most $\lfloor\log_2 s\rfloor$ coordinates. |
| What does the common center have to hit? | [PITResponse](PITResponse.lean) bounds the degree of a normalized minor by $s d\lfloor\log_2s\rfloor$ in a response matrix of block width $ds$. |
| Which quantities are actually computed? | [PITSearch](PITSearch.lean) combines individual rank witnesses, finds a center, and evaluates the original sum on a small grid. The proof chooses a minor. The program never searches for that minor. |
| How is each determinant evaluated? | [PITDeterminant](PITDeterminant.lean) and [PITDetCost](PITDetCost.lean) use a certified rank solver, a scalar pivot search and row replacements. |
| How do the costs compose? | [PITPack](PITPack.lean), [PITPrepare](PITPrepare.lean) and [PITCost](PITCost.lean) construct program certificates. [PITPoly](PITPoly.lean) proves polynomial bounds on their budgets. |

## Background

The formal dependency is the [bounded coefficient rank project](../edmonds-coefficient-rank/README.md), including its arithmetic model, certified elimination, field implementation and [common-center result](https://hexagonmath.org/pdf/2612.09187v2#page=6). The support argument is an evaluation version of the rank-concentration phenomenon in [Forbes, Saptharishi and Shpilka, Corollary 3.22](https://www.cs.tau.ac.il/~shpilka/publications/ForbesSS13.pdf#page=20). For principal minor equivalence and the two-term rank-one case see [Chatterjee, Ghosh, Gurjar and Raj](https://arxiv.org/abs/2410.01961).
