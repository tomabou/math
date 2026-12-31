# Weighted Linear Matroid Parity on a Word-RAM

[Complete paper](../paper/main.pdf) · [日本語論文](../paper/main-ja.pdf) · [Check both projects](../docs/VERIFICATION.md)

**A deterministic $O_{\varepsilon}(mn^{5/2+\varepsilon})$ time bound for minimum-weight parity bases over a fixed finite field, with polynomially bounded integer weights and logarithmic words. Formalized in Lean.**

Take a full-row-rank $m\times n$ matrix. Its columns come in pairs, each with an integer weight. Can you choose whole pairs that form a basis? If so, which choice has minimum total weight?

The [arithmetic-RAM proof](../docs/TECHNICAL-NOTE.md) counts exact price operations at unit cost. That leaves a question: **what happens when the numbers used to break ties no longer fit in one word?** This proof keeps the same exponent under the restrictions above. Lean checks the answer and the cost of the same program, starting with the encoded input and empty working memory.

## Start here

| If you want to… | Read |
|---|---|
| Understand the algorithm and the cost of comparisons | [Technical note](docs/TECHNICAL-NOTE.md) |
| Work through a rank-four instance and an infeasible case | [Two examples](docs/EXAMPLE.md) |
| Check the theorem and its hypotheses | [Main theorem](Lean/WordCPUMain.lean) → [exact statement](Lean/WordCPUEpsilon.lean) → [input promise](Lean/WordSourceAll.lean) |
| Inspect what counts as a step | [Machine and costs](Lean/WordCPUStage.lean), [determinism](Lean/WordCPUUnique.lean), [initial state](Lean/WordCPUSource.lean) |
| Reproduce the checks | [Verification guide](docs/VERIFICATION.md), [recorded result](final-checks.txt), [replay script](replay.sh) |
| Read a Japanese overview | [日本語の証明概要](PROOF-OVERVIEW.ja.md) |

## How to compare prices without a giant integer

The search needs the first coordinate at which two tie-breaking vectors differ. Split the coordinates into blocks. For a block with digit vectors $v_i$ and integer coefficients $c_i$, the [Gram comparator](Lean/WordGram.lean) uses

$$
c^\top Gc = \left\|\sum_i c_i v_i\right\|_2^2, \qquad G_{ij}=\langle v_i,v_j\rangle.
$$

A zero value lets the program skip the entire block. It inspects individual digits only in the first nonzero block. This test is exact because the calculation is over the **integers**, even when the input matrix is over a field of characteristic two. The time bound also pays for building and updating the tables.

## The exact claim

```lean
theorem deterministic_word_ram (d : Nat) (ε : ℝ) (h : 0 < ε) :
    EpsilonUniform d ε
```

For each fixed $d$ and $\varepsilon>0$, the program, word-width function and constants are chosen **before** the field, dimensions and input. There are $n=2g$ columns, with pair $i$ consisting of columns $2i$ and $2i+1$. Each weight satisfies $|w_i|\le(n+2)^d$. Full row rank does not imply that a paired basis exists. The program [returns a minimum-weight one or reports infeasibility](Lean/ParityEnumerate.lean).

With $L(n)=\lfloor\log_2(n+2)\rfloor+1$, the word width $b$ and charged time $t$ satisfy

$$
L(n)\le b(n)\le C_{\mathrm{word}}L(n),\qquad
t\le C_{\mathrm{time}}\max(1,m)\max(1,n)^{5/2+\varepsilon}.
$$

The unit floors cover empty inputs. The theorem uses the formal machine's [finite-field encoding](Lean/WordBootFiniteCodec.lean). It does not cover preprocessing a rank-deficient matrix, give an exponent of exactly $5/2$, or measure wall-clock performance.

## Verification status

The [reproduction guide](../docs/VERIFICATION.md) records the build, source check and two kernel replays for this distribution. All 4,210 local Lean files are unchanged. The [earlier record](final-checks.txt) and [release-specific notes](docs/VERIFICATION.md) explain the original checks and the revision of three modules.

See the [module order](modules.txt), [import graph](imports.tsv), [checksums](sources.sha256) and [upstream provenance](LICENSES/OAI-ORIGIN).
