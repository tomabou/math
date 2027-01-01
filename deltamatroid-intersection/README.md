# Fast Witness Recovery for Weighted Linear Delta-Matroid Intersection

[All papers](../README.md) · Run project commands from `deltamatroid-intersection/`.

**Kazuki Matoya** · Preprint and Lean 4 formalization · Editorial revision prepared 31 December 2026

[Hexagon 2612.09200](https://hexagonmath.org/2612.09200) · [Guarantees and revision history](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [Compare all 16 papers](../hexagon/README.md)

[Paper (PDF)](paper/main.pdf) · [Illustrated example](examples/triangle.html) · [TeX source](paper/main.tex) · [Main theorem](Delta/Main.lean#L50) · [Proof map](docs/proof-map.md) · [Verification](VERIFICATION.md) · [日本語](README.ja.md)

Suppose two graphs describe two ways to pair people. Which group of maximum total profit can be paired in **both** graphs, allowing the partners to change? On a triangle with profits $3,2,2$, everyone occurs in some optimum. Choosing the two people of profit two together still loses a unit. Even a correct optimum value leaves the problem of making compatible choices.

[Koana and Wahlström](https://doi.org/10.4230/LIPIcs.STACS.2025.62) asked whether one can recover an optimal common feasible set without paying for up to $N$ separate optimizations. This paper gives a recovery algorithm in a nonuniform unit-cost arithmetic and comparison model. It uses one labeling per trial, and its local membership decisions compare two $2\times 2$ determinants.

## Result

The input consists of two matrices with $A_i^{\mathsf T}=-A_i$ over the same field, two twists $S_i\subseteq E$, and signed integer weights. We maximize $\sum_{e\in Z} w_e$ subject to both principal minors on $Z\triangle S_i$ being nonzero. The diagonal may be nonzero in characteristic two.

For $N=|E|>0$, fixed $c>0$ and square products costing at most $Cb^\omega$ scalar operations including output, the path bound is

$$
\widetilde O\!\left(N^{\omega-1}\left(N+\sum_{e\in E}|w_e|\right)\right).
$$

- **Every tape** respects the bound and every set returned is feasible. Infeasible instances always give `none`. A single `none` need not establish infeasibility.
- **Over the random tape**, the probability of a correct answer is at least $1-(N+1)^{-c}$. The empty ground set costs one operation and gives `some ∅`.
- **Unit weights** give maximum cardinality in $\widetilde O(N^\omega)$ operations. The Lean proofs include [ordinary](Delta/Main.lean#L69) and [Strassen](Delta/Strassen.lean#L189) multiplication, so both corresponding bounds are unconditional.
- **Projected inputs** return the public solution and both private witnesses. [Corollary 9](Delta/Projected.lean#L411) uses $m=N+|X_1|+|X_2|+1$ in place of $N$ and charges at most an additional $6m$ operations.

The bound depends on weight magnitudes. It counts the execution of one finite program chosen before the instance and the tape, for a fixed ground type, field and parameters. Program size, construction time, bit complexity and space are outside this result. The exact bound is in [Theorem 1](paper/main.pdf) and [`Delta.bound`](Delta/Exponent.lean#L65).

## Where the speed comes from

1. **Protect the optimum once.** A label on each omission enters a polynomial determinant. If its lowest possible term survives at the root, a quadratic identity ensures that at least one decision at each step retains an optimum. No fresh randomness is needed during that search.
2. **Share work across decisions.** Restrict the remaining columns to a polynomial basis of the kernel of the fixed rows. This changes every determinant in the block by the same nonzero factor, preserving the order comparisons.
3. **Carry decisions between halves.** Solve the left half while the right is free. Return to the parent coordinates, impose the left decisions and solve the right half. A total degree bound keeps the work at each depth under control.

Figures 1–3 and Sections 1–2 of the [paper](paper/main.pdf) develop these ideas. The [triangle experiment](examples/triangle.py) illustrates exactly how a bad labeling can lose the optimum.

## Run the examples

Open [examples/triangle.html](examples/triangle.html) locally in a browser. Each cell represents a choice of two labels. Change the third to see why a zero root and a suboptimal answer occur in different trials. The file works offline in English and Japanese.

Use Python 3.10 or newer, with no third-party packages.

```sh
python3 reference
python3 examples/triangle.py
python3 examples/projected.py
```

Of the 343 labelings over $\mathbb F_7$, the triangle has 294 optimal answers, 42 feasible suboptimal answers and 7 zero root determinants. See [the trace](verification/triangle-results.txt) and the [prime-field solver](reference/README.md). These are independent checks of small examples. The Lean time bound applies to the [charged interpreter](Delta/Machine.lean#L47).

## Verify the proof

Use Git, Bash, Python 3.10+ and [Elan](https://leanprover-community.github.io/get_started.html). Run from the project root. The first build needs network access for the pinned dependencies.

```sh
python3 scripts/check-source.py
bash scripts/verify.sh
```

This checks 93 inputs, builds the Lean 4.37.1 library, audits 19 declarations, checks the regressions and replays 88 library modules. For the optional six-checker replay, run `python3 scripts/export.py --check all`. The [verification record](VERIFICATION.md) describes versions, trust assumptions, commands and results.

## Rebuild or cite the paper

```sh
python3 scripts/build-paper.py
```

This builds a PDF from the sole file in `dist/hexagon-source.zip`. See [typesetting instructions](paper/README.md), [citation metadata](CITATION.cff) and the [Japanese reading guide](docs/guide-ja.pdf). The manuscript discloses use of OpenAI Codex in mathematical development, formalization, verification runs, drafting and editorial revision.
