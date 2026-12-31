# Fourteen papers on combinatorial optimization and symbolic matrices

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon profile](https://hexagonmath.org/users/user_e73cc5d0-fd2b-4a93-9838-c080080ac94e) · [日本語](README.ja.md) · [Assumptions and bounds](bounds.md) · [BibTeX](matoya.bib) · [LaTeX template](template/)

This guide covers fourteen Hexagon records available on 31 December 2026. The record links give the public version history. The PDFs and reading guides point to repository manuscripts. Lean links open the relevant declaration at a specific commit. For a reproducible citation, identify the paper version and the proof revision separately.

## Where to start

- **Linear matroid intersection.** Choose 04348 for deterministic word RAM instructions including data movement. Choose 05444 for arbitrary common fields and real weights, with separate expected and worst-case operation counts.
- **Matching.** Follow the two unweighted searches in 05948 and their replacements in 06996. The general-graph algorithm in 09194 handles odd sets and reuses some of the bipartite routines.
- **Parity.** Compare paired matrix columns in 04817 with endpoint input in 10384. In 13268 each pair has a cost and the selected columns must form a basis. For the graphic case start with Figure 1, Algorithm 1 and Sections 15 and 16.
- **Delta-matroid intersection.** Compare the deterministic decision and recovery guarantees in 04675 with the high-probability optimality guarantee in 09200. In the latter, a failed trial leaves feasibility unresolved.
- **Edmonds' problem.** Start at 09001. Continue to 09187 for a fixed coefficient rank bound, 10471 for weighted degree and 12918 for faster rank computation on factors. Check the output mode before comparing bounds.

## Linear matroid intersection

### [2612.04348](https://hexagonmath.org/2612.04348) · Deterministic Weighted Linear Matroid Intersection on a Word RAM

The [arbitrary-field algorithm](https://hexagonmath.org/2612.05444v2) permits real weights and also optimizes common independent sets. It gives an expected arithmetic operation count and a separate worst-case bound. The present result concerns a size-r common basis, polynomially bounded signed integer weights and deterministic instructions on logarithmic words.

[PDF](https://github.com/tomabou/weighted-linear-matroid-intersection/blob/main/paper/main.pdf) · [TeX](https://github.com/tomabou/weighted-linear-matroid-intersection/blob/main/paper/main.tex) · [Guarantees and history](https://github.com/tomabou/weighted-linear-matroid-intersection/blob/main/paper/RECORD.md) · [`WMI.deterministic_word_ram`](https://github.com/tomabou/weighted-linear-matroid-intersection/blob/8cd450e01a02f2328b3f5060ef1c69c02cdb700a/WMI/DeterministicWordRAM.lean#L18)

### [2612.05444](https://hexagonmath.org/2612.05444) · A Strongly Polynomial Las Vegas Algorithm for Weighted Linear Matroid Intersection over Arbitrary Fields

The [word RAM result](https://hexagonmath.org/2612.04348v2) gives a deterministic instruction bound for full-row-rank matrices over a fixed finite field with polynomially bounded integer weights. Here one program works over every field, allows real weights and has an expected arithmetic bound. For bipartite graphs given by endpoints, [2612.05948v2](https://hexagonmath.org/2612.05948v2) and [2612.06996v1](https://hexagonmath.org/2612.06996v1) exploit the additional structure.

[PDF](https://github.com/tomabou/WMI_strong_nr32/blob/main/paper/main.pdf) · [TeX](https://github.com/tomabou/WMI_strong_nr32/blob/main/paper/main.tex) · [Guarantees and history](https://github.com/tomabou/WMI_strong_nr32/blob/main/paper/RECORD.md) · [`WLMI.uniform_rational`](https://github.com/tomabou/WMI_strong_nr32/blob/d7cf401f7be6f7259050771471047ce02cb5deed/WLMI.lean#L120)

## Weighted matching

### [2612.05948](https://hexagonmath.org/2612.05948) · Strongly Polynomial Weighted Bipartite Matching in $O(m\sqrt{n})$ Operations

The [binary isolation paper](https://hexagonmath.org/2612.06996v1) keeps the price and direction routines and replaces the two unweighted searches with binary costs and forest contraction. It gives $O_\varepsilon(1+m^{1+\varepsilon})$ operations for fixed positive slack and recovers this paper's bound in Corollary 9. The present paper develops the dynamic routines.

[PDF](https://github.com/tomabou/bi_matching_strong/blob/main/paper/main.pdf) · [TeX](https://github.com/tomabou/bi_matching_strong/blob/main/paper/main.tex) · [Guarantees and history](https://github.com/tomabou/bi_matching_strong/blob/main/paper/RECORD.md) · [`WM.weighted_bipartite_matching_full`](https://github.com/tomabou/bi_matching_strong/blob/d7a60450574ab857397865a1bceada6787fdeb0a/BitBound/Main.lean#L42)

### [2612.06996](https://hexagonmath.org/2612.06996) · Strongly Polynomial Weighted Bipartite Matching in $O_\varepsilon(m^{1+\varepsilon})$ Operations by Binary Isolation

The [earlier bipartite algorithm](https://hexagonmath.org/2612.05948v2) supplies dynamic price and direction queries. Initializing demands and recovering a matching by binary isolation remove the two unweighted searches. The [general-graph paper](https://hexagonmath.org/2612.09194v1) adapts the routines to transportation. Its expected and worst-case bounds concern a different, randomized algorithm.

[PDF](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/main/paper/main.pdf) · [TeX](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/main/paper/main.tex) · [Guarantees and history](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/main/paper/RECORD.md) · [`WM.weighted_bipartite_matching_strong`](https://github.com/tomabou/weighted_bipartite_matching_near_linear/blob/1c6e41980bf1ffa188b5c19cb06f74e883855f9b/BinaryNear/Main.lean#L312)

### [2612.09194](https://hexagonmath.org/2612.09194) · A Strongly Polynomial Las Vegas Algorithm for Weighted Matching in General Graphs

For bipartite graphs the deterministic bounds of [2612.05948v2](https://hexagonmath.org/2612.05948v2) and [2612.06996v1](https://hexagonmath.org/2612.06996v1) remain available. The general-graph algorithm reuses the latter library for transportation during price updates. It handles odd sets in the original graph and has separate expected and worst-case operation bounds.

[PDF](https://github.com/tomabou/weighted-matching/blob/main/paper/main.pdf) · [TeX](https://github.com/tomabou/weighted-matching/blob/main/paper/main.tex) · [Guarantees and history](https://github.com/tomabou/weighted-matching/blob/main/paper/RECORD.md) · [`GM.main`](https://github.com/tomabou/weighted-matching/blob/6953bc2c1e196ed761f5c06e2924056fe3f61ad1/GeneralMatching/Main.lean#L37)

## Matroid parity

### [2612.04817](https://hexagonmath.org/2612.04817) · Improved Deterministic Time Bounds for Linear Matroid Parity over Arbitrary Fields

[Graphic matroid parity](https://hexagonmath.org/2612.10384v1) exploits endpoint input to avoid a dense matrix. On $v$ vertices and $n$ edge pairs it takes $O(v+n\sqrt v\log(2v))$ unit-cost operations. The general linear result here accepts full-row-rank matrices of positive rank. On the binary incidence representation with one row removed per component, $M=2n$ and $r$ is the vertex count minus the number of components.

[PDF](https://github.com/tomabou/linear_matroid_parity_nr32/blob/main/paper/paper.pdf) · [TeX](https://github.com/tomabou/linear_matroid_parity_nr32/blob/main/paper/paper.tex) · [Guarantees and history](https://github.com/tomabou/linear_matroid_parity_nr32/blob/main/paper/RECORD.md) · [`UMP.any_field_core`](https://github.com/tomabou/linear_matroid_parity_nr32/blob/e239aabf281d5200566e0c545d35a6824c868acb/UMP/UnitDeterministic.lean#L118)

### [2612.10384](https://hexagonmath.org/2612.10384) · A Deterministic Algorithm for Graphic Matroid Parity

The [linear matroid parity algorithm](https://hexagonmath.org/2612.04817v1) takes a full-row-rank matrix of positive rank with paired columns. For a binary incidence matrix, delete one row per connected component to obtain independent rows. Its fixed finite field bound on a binary incidence representation is $O_\varepsilon(mr^{3/2+\varepsilon})$ for positive rank $r$ and $m$ pairs. The graphic algorithm works directly with endpoints, uses tree queries and achieves $O(n+m\sqrt n\log(2n))$ time on the original graph. Table 1 compares simplified instances.

[PDF](../graphic-matroid-parity/paper/paper.pdf) · [TeX](../graphic-matroid-parity/paper/paper.tex) · [Guarantees and history](../graphic-matroid-parity/paper/RECORD.md) · [`GMP.main`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/graphic-matroid-parity/GMP.lean#L70)

### [2612.13268](https://hexagonmath.org/2612.13268) · A Deterministic $O_\varepsilon(mn^{5/2+\varepsilon})$ Algorithm for Weighted Linear Matroid Parity

[Linear matroid parity](https://hexagonmath.org/2612.04817) maximizes the number of independent pairs, even when no such set spans. Here an admissible choice must be a basis and minimizes total cost. [Graphic matroid parity](https://hexagonmath.org/2612.10384) uses endpoints and maximizes the number of edge pairs forming a forest.

[PDF](../weighted-linear-matroid-parity/paper/main.pdf) · [TeX](../weighted-linear-matroid-parity/paper/main.tex) · [Guarantees and history](../weighted-linear-matroid-parity/paper/RECORD.md) · [`WeightedLinearMatroidParity.timeBound`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-linear-matroid-parity/Lean/PortEpochWeightedParityMain.lean#L9)

## Delta-matroid intersection

### [2612.04675](https://hexagonmath.org/2612.04675) · A Deterministic Strongly Polynomial Algorithm for Weighted Linear Delta-Matroid Intersection

[Fast Witness Recovery](https://hexagonmath.org/2612.09200v1) allows a nonzero diagonal in characteristic two and achieves a near-matrix-multiplication path bound for small integer weights in a nonuniform randomized model. Here alternating matrices admit a deterministic answer for weights in any ordered field, with a weight-independent operation count and an explicit space bound. Both methods return both private witnesses.

[PDF](https://github.com/tomabou/WeightedLDMI/blob/main/paper/paper.pdf) · [TeX](https://github.com/tomabou/WeightedLDMI/blob/main/paper/paper.tex) · [Guarantees and history](https://github.com/tomabou/WeightedLDMI/blob/main/paper/RECORD.md) · [`LDMI.weighted_ldmi`](https://github.com/tomabou/WeightedLDMI/blob/4bf4af0f4c5ce31640b2c1701b77401517dd2573/LDMI/Main.lean#L22)

### [2612.09200](https://hexagonmath.org/2612.09200) · Fast Witness Recovery for Weighted Linear Delta-Matroid Intersection

The [deterministic algorithm](https://hexagonmath.org/2612.04675v2) handles ordered-field weights and alternating matrices in $O(m^5)$ operations and $O(m^3)$ words, counting private indices and one extra index in $m$. The randomized method here allows a nonzero diagonal in characteristic two and a near-matrix-multiplication path bound for small integer weights. A single failure cannot certify infeasibility.

[PDF](https://github.com/tomabou/deltamatroid-intersection/blob/main/paper/main.pdf) · [TeX](https://github.com/tomabou/deltamatroid-intersection/blob/main/paper/main.tex) · [Guarantees and history](https://github.com/tomabou/deltamatroid-intersection/blob/main/paper/RECORD.md) · [`Delta.weighted_delta_intersection`](https://github.com/tomabou/deltamatroid-intersection/blob/9b5e57bc60f285f3674bad76a0fd12a35676eee5/Delta/Main.lean#L50)

## Edmonds' problem

### [2612.09001](https://hexagonmath.org/2612.09001) · A Deterministic Algorithm for Edmonds' Problem with Coefficients of Rank at Most Two

This algorithm takes explicit coefficient matrices and returns a rank, a minor and a witnessing point. [2612.12918](https://hexagonmath.org/2612.12918) gives a subcubic bound for factored rank-two inputs, with an extra scan for dense matrices. [2612.09187](https://hexagonmath.org/2612.09187) computes the rank for any fixed coefficient rank bound, with a polynomial depending on that bound.

[PDF](https://github.com/tomabou/edmonds-2r/blob/main/paper/main.pdf) · [TeX](https://github.com/tomabou/edmonds-2r/blob/main/paper/main.tex) · [Guarantees and history](https://github.com/tomabou/edmonds-2r/blob/main/paper/RECORD.md) · [`SymbolicRank.edmonds_rank_two`](https://github.com/tomabou/edmonds-2r/blob/4627b6452ae9a4ae4dc472280da5f849c7d0e064/lean/Edmonds.lean#L75)

### [2612.09187](https://hexagonmath.org/2612.09187) · A Deterministic Polynomial-Time Algorithm for Edmonds' Problem with Bounded Coefficient Rank

For any fixed coefficient rank bound, this paper returns the commutative rank. At rank bound two, [2612.09001](https://hexagonmath.org/2612.09001) and [2612.12918](https://hexagonmath.org/2612.12918) also recover a point and a minor. On square inputs [2612.10471](https://hexagonmath.org/2612.10471) instead optimizes the weight of a determinant monomial.

[PDF](../edmonds-coefficient-rank/paper/main.pdf) · [TeX](../edmonds-coefficient-rank/paper/main.tex) · [Guarantees and history](../edmonds-coefficient-rank/paper/RECORD.md) · [`BoundedRank.fixed_coefficient_rank`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/edmonds-coefficient-rank/Main.lean#L59)

### [2612.10471](https://hexagonmath.org/2612.10471) · A Strongly Polynomial Algorithm for Weighted Edmonds' Problem with Bounded Coefficient Rank

This paper optimizes signed integer weights of determinant monomials in a square pencil. At zero weights it tests whether the matrix has full rank. [2612.09187](https://hexagonmath.org/2612.09187) also handles rectangular inputs and computes the rank even in the singular case. [2612.12918](https://hexagonmath.org/2612.12918) recovers a point and a minor for coefficient ranks at most two.

[PDF](../weighted-edmonds/paper/main.pdf) · [TeX](../weighted-edmonds/paper/main.tex) · [Guarantees and history](../weighted-edmonds/paper/RECORD.md) · [`WeightedEdmonds.strong_degree`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-edmonds/WeightedEdmonds.lean#L20)

### [2612.12918](https://hexagonmath.org/2612.12918) · A Deterministic Subcubic Algorithm for Edmonds' Problem with Rank-Two Coefficients

This paper speeds up rank and witness recovery for factored rank-two inputs. For the explicit matrices of [2612.09001](https://hexagonmath.org/2612.09001), reading and factoring the coefficients can cost cubic time. [2612.09187](https://hexagonmath.org/2612.09187) allows any fixed rank bound. [2612.10471](https://hexagonmath.org/2612.10471) optimizes the weight of a determinant monomial, a different objective from lexicographic support recovery.

[PDF](../rank2-edmonds/paper/main.pdf) · [TeX](../rank2-edmonds/paper/main.tex) · [Guarantees and history](../rank2-edmonds/paper/RECORD.md) · [`Rank2.compiled`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/rank2-edmonds/Rank2/Compiled.lean#L24)
