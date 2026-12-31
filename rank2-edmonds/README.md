# A Deterministic Subcubic Algorithm for Edmonds' Problem with Rank-Two Coefficients

**Kazuki Matoya** · [日本語](README.ja.md) · [Main theorem](Rank2/Compiled.lean) · [Verification](VERIFY.md) · [Guide to the proofs](GUIDE.md) · [Paths from the main theorem](checks/Routes.md)

[Hexagon 2612.12918](https://hexagonmath.org/2612.12918) · [TeX](paper/main.tex) · [Guarantees and revision history](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [Compare all 14 papers](https://github.com/tomabou/math/blob/main/hexagon/README.md)

Section 11 of the [paper](paper/main.pdf) relates Theorem 1.1 to the two output modes of the uniform Lean 4 program and the separate results for explicit witnesses.

For independent commuting variables over an arbitrary field $K$, let

$$
 A(X)=A_0+\sum_{i=1}^m X_i U_i V_i,\qquad
 A_0\in K^{n\times p},\quad U_i\in K^{n\times2},\quad V_i\in K^{2\times p}.
$$

The target is the rank over $K(X)$. This is the largest order of a nonzero minor polynomial. Over a small finite field it can exceed the rank attained by every assignment in $K$.

## The uniform theorem

[`Rank2.compiled`](Rank2/Compiled.lean) takes only $0<\varepsilon$ as a mathematical hypothesis. One precision index and one finite list of natural numbers are fixed before either output mode, the dimensions, the field with equality, and the input. The two modes share this choice.

Let $N=1+n+p+m$, $M=1+m$ and $R=1+\min(m,np)$. The following are worst-case bounds on factored inputs, measured in unit arithmetic, comparison, index and individual array operations.

| Mode | Guaranteed output | Work, for every fixed $\varepsilon>0$ |
|---|---|---|
| `full = false` | Symbolic rank | $O_\varepsilon(N^{9/4+\varepsilon}+M^{599/200+\varepsilon})$ |
| `full = true` | Rank and lexicographically least rank-preserving mask | $O_\varepsilon(N^{9/4+\varepsilon}+M^{7/2+\varepsilon})$ |

The theorem also gives the bound $O_\varepsilon(N^{9/4+\varepsilon}+M R^{5/4+\varepsilon}+R^{\beta+\varepsilon})$ with $\beta=599/200$ or $7/2$ respectively. For dense coefficient arrays promised to have rank at most two, the separate scan and factorization charge is $800(m+1)np+400N$. The constant matrix is unrestricted. Zero dimensions are included.

* [`Rank2.compiled_strict`](Rank2/Compiled.lean) fixes $\varepsilon=1/1000$ and gives $N$ exponents $2.996$ and $3.501$ on factored inputs.
* [`Rank2.compiled_width`](Rank2/OnFactors.lean) gives bounds in $M$ alone under the stated aspect condition, in particular when $n+p=O(M)$.
* [`UniformResult.Statement`](Rank2/UniformResult/Statement.lean) relates the answer, work and monitored peak height to **one execution**. The monitor can be changed without changing the result or work.
* [`Complete.Binary`](Rank2/Complete/Binary.lean) and [`Lengths`](Rank2/Complete/Lengths.lean) cover polynomial binary lengths for rational inputs, including intermediate field elements and temporary integers for rational arithmetic.

## What the mask certifies

A zero bit sets the corresponding variable to zero. In the input order, zero precedes one. [`Pencil.Solution`](Rank2/Complete/Support.lean) proves that every retained variable is necessary and that the mask comes first among all masks preserving the symbolic rank. It also gives a nonzero term of a maximum minor with precisely that support, and realization on the support by any given two distinct nonzero scalars in an extension. These last two are existence properties of the uniform output.

For example, $\operatorname{diag}(X_0+X_1,X_0+X_2)$ gives `[false,true,true]` even though `[true,false,false]` has smaller cardinality. See the [formal example](Rank2/Device/Example.lean). Lean uses zero-based indices, while the paper numbers variables from one.

Separate theorems about programs selected for each input shape give explicit [three-value labels and a minor](Rank2/Forest/GridCanonical.lean) and [a deletion-minimal support, exponents and signed coefficient](Rank2/Forest/GridComplete.lean). The sharper rectangular estimates of §9.6, the bounds depending on the support size and the rank gain in §§9.7–9.8, and the projected linear delta-matroid algorithms of §10 are results of the paper. The uniform Lean theorem does not assert them.

## Checking the development

With Git, Bash, `sha256sum` and [elan](https://leanprover-community.github.io/get_started.html) installed, run from the repository root

```sh
cd rank2-edmonds
bash verify.sh
```

The toolchain is Lean 4.34.1. The first run obtains the pinned dependencies and the mathlib cache. Allow ample disk space and several hours for the build and the fresh kernel replay. Use `bash verify.sh --cached` if the dependencies and cache are already present. See [VERIFY.md](VERIFY.md) for the individual checks, recorded results and a shorter way to inspect just the theorem.

The result is an asymptotic existence and correctness theorem. No practical table of the very large multiplication constants is distributed. [Examples.lean](Examples.lean) tests small computations and parts of the implementation.

The unmodified sources in [vendor/OAI](vendor/OAI) come from OpenAI Math, with [origin and revision](vendor/ORIGIN.md) and the upstream [Apache 2.0 license](vendor/LICENSE). These files provide the integral matrix multiplication theorem used by [Rank2/Integral.lean](Rank2/Integral.lean). OpenAI Codex assisted in the development and checking of the proofs and documentation.
