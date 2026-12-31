# A deterministic $\widetilde O_{F,\varepsilon}(nr^{5/3+\varepsilon}\log(W+2))$ algorithm for weighted linear matroid parity

[English paper](paper/main.pdf) · [日本語論文](paper/main-ja.pdf) · [Paper and source map](paper/README.md)

**Kazuki Matoya** · Lean 4.34.1 · [日本語](README.ja.md) · [Proof guide](docs/ProofGuide.md) · [Verification](VERIFICATION.md)

Given a matrix whose columns are partitioned into weighted pairs, choose pairs of maximum total weight such that **all their columns together are linearly independent**. The Lean theorem constructs one deterministic, terminating program for all input sizes over the chosen field. It proves optimality and a time bound for the same execution.

## Relation to the earlier paper

For positive full row rank, [Hexagon 2612.13268, Theorem 1.1 and Corollary 10.1](https://hexagonmath.org/abs/2612.13268v1) give an $O_\varepsilon(rn^{5/2+\varepsilon})$ arithmetic RAM bound in the notation used here. That bound does not depend on the magnitudes of the weights. The present algorithm processes integer weights one digit at a time, reducing the dependence on the number of columns to linear up to logarithmic factors. Section 3.1 charges the two copies symmetrically. The two Lean developments are separate projects.

## The theorem

[`NR53.weighted_linear_matroid_parity`](NR53/Main.lean#L32) assumes `[Field F] [DecidableEq F]` and a real $\varepsilon>0$. The program and constants $C>0$ and $d\in\mathbb N$ are chosen before the input. The input consists of an $r\times n$ matrix over $F$, a bijection from the $p$ pair identifiers and their two sides to the $n=2p$ column identifiers, and signed integer weights.

The program returns a Boolean mask indexed by the original pair identifiers. Write $A_J$ for the columns of the chosen pairs. Then $\operatorname{rank}_F A_J=2|J|$, and no feasible set has larger total weight. The returned mask and elapsed time are unique for the program even when several sets are optimal.

For $r,n>0$ and any $W$ with $|w_i|\le W$, the running time satisfies

$$
t\le C\,n\,r^{5/3+\varepsilon} L(n+r)^d L(W),\qquad L(x)=\lfloor\log_2(x+2)\rfloor .
$$

The program computes the weight scale from the input. It does not receive $W$. If either dimension is zero, it returns the all-false default array in constant time. The theorem covers characteristic two, repeated column values, dependent rows and negative weights. It does not require a perfect parity basis.

## Start with three pairs

Suppose the pairs are $(e_1,e_2)$, $(e_1,e_3)$ and $(e_2,e_4)$ with weights $5,3,3$. The heaviest pair conflicts with each of the others. Taking the two lighter pairs gives a permuted basis and weight $6$. [`NR53.Examples.fast_example`](NR53/Worked.lean) proves that the program returns `[false, true, true]` on the three pair identifiers for any input column order.

## Read or check the proof

From the root of [tomabou/math](https://github.com/tomabou/math), change to this directory before running Lake or checking the digests.

~~~sh
cd weighted-linear-matroid-parity-nr53
~~~

See [paper/](paper/README.md) for the standalone LaTeX sources, both PDFs and a searchable correspondence between the paper and the formalization.


```lean
import NR53.Main

#check NR53.weighted_linear_matroid_parity
#print axioms NR53.weighted_linear_matroid_parity
```

| Question | Starting point |
| --- | --- |
| How does the algorithm work? | [The two copies, weight scaling and restoration](docs/ProofGuide.md) |
| Why does the exponent equal $5/3+\varepsilon$? | [Costs for one digit](docs/ProofGuide.md#the-exponent) and the [detailed derivation in Japanese](docs/Bounds.ja.md) |
| Which operations are charged? | [Primitive programs](NR53/Machine.lean), [delayed reads](NR53/DelayFlow.lean) and the [execution audit](NR53/InitLabReadAudit.lean) |
| What was checked? | [Verification record](VERIFICATION.md), [axioms](checks/all-axioms.txt) and [theorem dependencies](checks/trace.txt) |

After downloading this directory, open [`proof-index.html`](proof-index.html) locally in a modern browser to search 40,076 declarations across the 3,465 files in `NR53/`. The Japanese interface works offline. Press `/` and search for a Lean name such as `square_product` or `paid_eliminate`. For a first pass without compiling, read the [recorded type and axiom output](checks/axioms.txt).

To check file integrity on Linux or WSL, run `sha256sum --check --quiet SHA256SUMS` from this project directory. To reproduce the Lean checks with [Elan](https://github.com/leanprover/elan) installed and the pinned dependencies available, run

```sh
bash scripts/replay.sh
```

The script performs a full build and kernel replay. [Verification](VERIFICATION.md) lists the commands individually and distinguishes the original build record from the packaging checks.

## Scope and attribution

This is a proof of program existence in the **unit-cost arithmetic and comparison model**. It counts scalar operations and single-cell accesses, including the cost of preparing and reading deferred tables. The [proof guide](docs/ProofGuide.md#the-cost-model) gives the precise scope of the integer-operation audit. The time bound does not measure bit operations or Word RAM instructions. [Examples.lean](Examples.lean) includes an executable small-instance reference solver. The fast program is presented through its Lean existence theorem.

This project bundles the required [UMP sources](LICENSES/UMP-ORIGIN) from the author's unweighted work and [OAI sources](LICENSES/OAI-ORIGIN) from [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) under the accompanying [Apache 2.0 terms](LICENSES/OAI-Apache-2.0.txt) for OAI. Lake fetches [mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) separately.

When citing the formalization, use [CITATION.cff](CITATION.cff) and identify the revision by commit or the [proof-input manifest](checks/proof-inputs.sha256).
