# Weighted Linear Delta-Matroid Intersection in Deterministic $O_\varepsilon(N^{5/2+\varepsilon}\log(2+W))$ Time

[English paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Abstract](paper/abstract.txt) · [Paper and source map](paper/README.md)

**Kazuki Matoya** · Lean 4.28.0 · [日本語](README.ja.md) · [Proof guide](docs/MAIN.md) · [Verification](VERIFICATION.md)

Choose a set of maximum total weight that both matrices can complete to a feasible set. The algorithm returns the common set and one completion on each side, or reports that no common feasible set exists. The paper gives a self-contained proof. The Lean formalization derives the answer and the operation count from the same execution.

## Relation to the earlier paper

[Hexagon 2612.04675](https://hexagonmath.org/2612.04675) gives a deterministic $O(N^5)$ bound for weights in an ordered field. Here the weights are signed integers. Processing them one digit at a time reduces the exponent of $N$ to $5/2+\varepsilon$ with a logarithmic dependence on the maximum weight magnitude. The new bound also covers skew-symmetric inputs with nonzero diagonal in characteristic two.

## Result

Let two skew-symmetric matrices over a common field have the respective index sets $E\sqcup P_1$ and $E\sqcup P_2$. Each matrix has its own twist $T_i$. Given signed integer weights on $E$, find a maximum-weight public set $F$ and private witnesses $Z_i\subseteq P_i$ such that

$$
\det A_i[(F\sqcup Z_i)\triangle T_i]\ne 0 \qquad (i=1,2).
$$

If there is no common feasible set the algorithm reports infeasibility. For each fixed $\varepsilon>0$ there is one deterministic program for all fields with a zero test and for all inputs. Its operation count is

$$
O_\varepsilon\!\left(N^{5/2+\varepsilon}\log(2+W)\right),
\qquad N=1+|E|+|P_1|+|P_2|,\quad W=\max(\{0\}\cup\{|w_e|:e\in E\}).
$$

The bound counts unit-cost field operations, scalar arithmetic and comparisons, indexing and single-entry array accesses. The weight operations include integer multiplication and division by two with rounding down. The finite matrix multiplication formulas may depend on $\varepsilon$. This is an existence theorem for costed pseudocode. It makes no bit complexity, memory bound or Lean runtime claim.

## Inspect the theorem

[**FastLDMI.weighted_linear_delta_matroid_intersection**](FastLDMI/Main.lean#L54) relates the output, termination, optimality, finite execution records and their cost. A second file states [the determinant formulation and the operation-count corollaries](FastLDMI/Statement.lean).

~~~lean
import FastLDMI

#check FastLDMI.weighted_linear_delta_matroid_intersection
#check FastLDMI.explicit_D25W
#check FastLDMI.unit_cost_D25W
#check FastLDMI.answered_D25W
#print axioms FastLDMI.weighted_linear_delta_matroid_intersection
~~~

## Build

Run these commands from the directory containing this README. Install Git and [Elan](https://github.com/leanprover/elan) first. The initial build is large.

~~~sh
bash scripts/check.sh --sources
lake build +FastLDMI
lake env lean -j1 -DautoImplicit=false Audit.lean
~~~

For all supplementary results, dependency and cost checks and a fresh Lean kernel replay, use Bash.

~~~sh
bash scripts/check.sh --cache --fresh
~~~

The [verification guide](VERIFICATION.md) explains the checks, the dependency pins and the scope of the recorded run. The [model](docs/Metering.md), [matrix algorithms](FastLDMI/MM/README.md), [execution log](docs/Execution.md) and [call accounting](docs/ServiceFees.md) have separate guides.

## Sources

The project uses [WeightedLDMI](https://github.com/tomabou/WeightedLDMI/tree/4bf4af0f4c5ce31640b2c1701b77401517dd2573) as a Lake dependency. See [the reduction and prior results](docs/MATOYA.md). The included subset of OpenAI's tensor formalization is documented in [OAI-ORIGIN](LICENSES/OAI-ORIGIN) with its [Apache 2.0 license](LICENSES/OAI-Apache-2.0.txt). The license in that directory applies to the indicated third-party sources.

OpenAI Codex assisted with the mathematical development, formalization, verification and preparation of the manuscript.
