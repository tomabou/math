# Twenty papers on combinatorial optimization and symbolic matrices

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [Hexagon profile](https://hexagonmath.org/users/user_e73cc5d0-fd2b-4a93-9838-c080080ac94e) · [日本語](README.ja.md) · [Assumptions and bounds](bounds.md) · [BibTeX](matoya.bib) · [LaTeX template](template/)

This guide groups 20 papers by problem. Paper numbers link to the Hexagon version history. Lean declarations link to specific commits. When citing a result, identify the manuscript version and the proof revision separately.

## Where to start

- **Linear matroid intersection.** Choose 04348 for deterministic word RAM instructions including data movement. Choose 05444 for arbitrary common fields and real weights, with separate expected and worst-case operation counts.
- **Matching.** Follow the two unweighted searches in 05948 and their replacements in 06996. The general-graph algorithm in 09194 handles odd sets and reuses some of the bipartite routines.
- **Parity.** For the largest number of independent pairs, start with 04817 for matrices or 10384 for graphs given by endpoints. With weights, choose 13268 for a minimum-cost basis or compare 00763 and NR15 for a maximum-weight independent set of pairs, even when no parity basis exists.
- **Delta-matroid intersection.** Compare the deterministic decision and recovery guarantees in 04675 with the high-probability optimality guarantee in 09200. In the latter, a failed trial leaves feasibility unresolved. For a deterministic algorithm with integer weights, see [Weighted linear delta-matroid intersection by scaling](../weighted-linear-delta-matroid-intersection-scaling/).
- **Edmonds' problem.** Start at 09001. Continue to 09187 for a fixed coefficient rank bound, 10471 for weighted degree and 12918 for faster rank computation on factors. Check the output mode before comparing bounds.
- **Polynomial identity testing.** Start with 09187 for a single determinant. [13433](https://hexagonmath.org/2612.13433) tests whether several determinants cancel in a weighted sum.

## Linear matroid intersection

### [2612.04348](https://hexagonmath.org/2612.04348) · Deterministic Weighted Linear Matroid Intersection on a Word RAM

The [arbitrary-field algorithm](https://hexagonmath.org/2612.05444v2) permits real weights and also optimizes common independent sets. It gives an expected arithmetic operation count and a separate worst-case bound. The present result concerns a size-r common basis, polynomially bounded signed integer weights and deterministic instructions on logarithmic words.

[PDF](../weighted-linear-matroid-intersection/paper/main.pdf) · [TeX](../weighted-linear-matroid-intersection/paper/main.tex) · [Guarantees and history](../weighted-linear-matroid-intersection/paper/RECORD.md) · [`WMI.deterministic_word_ram`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-matroid-intersection/WMI/DeterministicWordRAM.lean#L18)

### [2612.05444](https://hexagonmath.org/2612.05444) · A Strongly Polynomial Las Vegas Algorithm for Weighted Linear Matroid Intersection over Arbitrary Fields

The [word RAM result](https://hexagonmath.org/2612.04348v2) gives a deterministic instruction bound for full-row-rank matrices over a fixed finite field with polynomially bounded integer weights. Here one program works over every field, allows real weights and has an expected arithmetic bound. For bipartite graphs given by endpoints, [2612.05948v2](https://hexagonmath.org/2612.05948v2) and [2612.06996v1](https://hexagonmath.org/2612.06996v1) exploit the additional structure.

[PDF](../weighted-linear-matroid-intersection-nr32/paper/main.pdf) · [TeX](../weighted-linear-matroid-intersection-nr32/paper/main.tex) · [Guarantees and history](../weighted-linear-matroid-intersection-nr32/paper/RECORD.md) · [`WLMI.uniform_rational`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-matroid-intersection-nr32/WLMI.lean#L120)

## Weighted matching

### [2612.05948](https://hexagonmath.org/2612.05948) · Strongly Polynomial Weighted Bipartite Matching in $O(m\sqrt{n})$ Operations

The [binary isolation paper](https://hexagonmath.org/2612.06996v1) keeps the price and direction routines and replaces the two unweighted searches with binary costs and forest contraction. It gives $O_\varepsilon(1+m^{1+\varepsilon})$ operations for fixed positive slack and recovers this paper's bound in Corollary 9. The present paper develops the dynamic routines.

[PDF](../weighted-bipartite-matching/paper/main.pdf) · [TeX](../weighted-bipartite-matching/paper/main.tex) · [Guarantees and history](../weighted-bipartite-matching/paper/RECORD.md) · [`WM.weighted_bipartite_matching_full`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-bipartite-matching/BitBound/Main.lean#L42)

### [2612.06996](https://hexagonmath.org/2612.06996) · Strongly Polynomial Weighted Bipartite Matching in $O_\varepsilon(m^{1+\varepsilon})$ Operations by Binary Isolation

The [earlier bipartite algorithm](https://hexagonmath.org/2612.05948v2) supplies dynamic price and direction queries. Initializing demands and recovering a matching by binary isolation remove the two unweighted searches. The [general-graph paper](https://hexagonmath.org/2612.09194v1) adapts the routines to transportation. Its expected and worst-case bounds concern a different, randomized algorithm.

[PDF](../weighted-bipartite-matching-near-linear/paper/main.pdf) · [TeX](../weighted-bipartite-matching-near-linear/paper/main.tex) · [Guarantees and history](../weighted-bipartite-matching-near-linear/paper/RECORD.md) · [`WM.weighted_bipartite_matching_strong`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-bipartite-matching-near-linear/BinaryNear/Main.lean#L312)

### [2612.09194](https://hexagonmath.org/2612.09194) · A Strongly Polynomial Las Vegas Algorithm for Weighted Matching in General Graphs

For bipartite graphs the deterministic bounds of [2612.05948v2](https://hexagonmath.org/2612.05948v2) and [2612.06996v1](https://hexagonmath.org/2612.06996v1) remain available. The general-graph algorithm reuses the latter library for transportation during price updates. It handles odd sets in the original graph and has separate expected and worst-case operation bounds.

[PDF](../weighted-matching/paper/main.pdf) · [TeX](../weighted-matching/paper/main.tex) · [Guarantees and history](../weighted-matching/paper/RECORD.md) · [`GM.main`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-matching/GeneralMatching/Main.lean#L37)

### [2701.00570](https://hexagonmath.org/2701.00570) · [Finding Pfaffian Orientations in Polynomial Time](../pfaffian-recognition/)

Can we orient the edges so that every perfect matching has the same sign in the Pfaffian expansion? A graph with $m$ edges may have exponentially many perfect matchings, yet at most $m+2$ binary equations suffice. The algorithm uses polynomial identity testing to find sign violations and constructs an orientation or reports that none exists in deterministic polynomial time.

[English PDF](../pfaffian-recognition/paper/main.pdf) · [TeX](../pfaffian-recognition/paper/main.tex) · [日本語 PDF](../pfaffian-recognition/paper/main-ja.pdf) · [日本語 TeX](../pfaffian-recognition/paper/main-ja.tex) · [Paper record](../pfaffian-recognition/paper/RECORD.md) · [`Pfaffian.pfaffian_recognition_in_p`](https://github.com/tomabou/math/blob/8b56052b7c97f34f34882b74042a18db7626b1a9/pfaffian-recognition/PfaffianRecognition/Main.lean#L120)

## Directed graphs

### [2701.01213](https://hexagonmath.org/2701.01213) · [A Deterministic Polynomial-Time Algorithm for the Shortest Even Directed Cycle](../shortest-even-directed-cycle/)

Two opposite arcs form a cycle of length two. Traversing a directed triangle twice gives an even walk but repeats vertices. The deterministic algorithm finds a shortest simple even directed cycle in polynomial time or reports that none exists.

[Paper](../shortest-even-directed-cycle/paper/main.pdf) · [SEDC.shortest_even_directed_cycle](https://github.com/tomabou/math/blob/fcd490c358f38d28a2af28a7f5563c3da3c639f1/shortest-even-directed-cycle/SEDC.lean#L25) · [Verification](../shortest-even-directed-cycle/docs/Verification.md)

## Matroid parity

### [2612.04817](https://hexagonmath.org/2612.04817) · Improved Deterministic Time Bounds for Linear Matroid Parity over Arbitrary Fields

[Graphic matroid parity](https://hexagonmath.org/2612.10384v1) exploits endpoint input to avoid a dense matrix. On $v$ vertices and $n$ edge pairs it takes $O(v+n\sqrt v\log(2v))$ unit-cost operations. The general linear result here accepts full-row-rank matrices of positive rank. On the binary incidence representation with one row removed per component, $M=2n$ and $r$ is the vertex count minus the number of components.

[PDF](../linear-matroid-parity/paper/paper.pdf) · [TeX](../linear-matroid-parity/paper/paper.tex) · [Guarantees and history](../linear-matroid-parity/paper/RECORD.md) · [`UMP.any_field_core`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/linear-matroid-parity/UMP/UnitDeterministic.lean#L118)

### [2612.10384](https://hexagonmath.org/2612.10384) · A Deterministic Algorithm for Graphic Matroid Parity

The [linear matroid parity algorithm](https://hexagonmath.org/2612.04817v1) takes a full-row-rank matrix of positive rank with paired columns. For a binary incidence matrix, delete one row per connected component to obtain independent rows. Its fixed finite field bound on a binary incidence representation is $O_\varepsilon(mr^{3/2+\varepsilon})$ for positive rank $r$ and $m$ pairs. The graphic algorithm works directly with endpoints, uses tree queries and achieves $O(n+m\sqrt n\log(2n))$ time on the original graph. Table 1 compares simplified instances.

[PDF](../graphic-matroid-parity/paper/paper.pdf) · [TeX](../graphic-matroid-parity/paper/paper.tex) · [Guarantees and history](../graphic-matroid-parity/paper/RECORD.md) · [`GMP.main`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/graphic-matroid-parity/GMP.lean#L70)

### [2612.13268](https://hexagonmath.org/2612.13268) · A Deterministic $O_\varepsilon(mn^{5/2+\varepsilon})$ Algorithm for Weighted Linear Matroid Parity

[Linear matroid parity](https://hexagonmath.org/2612.04817) maximizes the number of independent pairs, even when no such set spans. Here an admissible choice must be a basis and minimizes total cost. [Graphic matroid parity](https://hexagonmath.org/2612.10384) uses endpoints and maximizes the number of edge pairs forming a forest.

[PDF](../weighted-linear-matroid-parity/paper/main.pdf) · [TeX](../weighted-linear-matroid-parity/paper/main.tex) · [Guarantees and history](../weighted-linear-matroid-parity/paper/RECORD.md) · [`WeightedLinearMatroidParity.timeBound`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-linear-matroid-parity/Lean/PortEpochWeightedParityMain.lean#L9)

### [2701.00763](https://hexagonmath.org/2701.00763) · A Deterministic $\widetilde O_{F,\varepsilon}(nr^{5/3+\varepsilon}\log(W+2))$ Algorithm for Weighted Linear Matroid Parity

In the [three-pair example](../weighted-linear-matroid-parity-nr53/README.md#start-with-three-pairs), the pair of weight 5 rules out both pairs of weight 3. The two lighter pairs together give 6. NR53 maximizes total weight subject to joint column independence, even for matrices with dependent rows. Processing signed integer weights one digit at a time gives a running time linear in the column count up to logarithmic factors for fixed row count and weight bound.

[PDF](../weighted-linear-matroid-parity-nr53/paper/main.pdf) · [TeX](../weighted-linear-matroid-parity-nr53/paper/main.tex) · [日本語 PDF](../weighted-linear-matroid-parity-nr53/paper/main-ja.pdf) · [日本語 TeX](../weighted-linear-matroid-parity-nr53/paper/main-ja.tex) · [Proof guide](../weighted-linear-matroid-parity-nr53/paper/README.md) · [`NR53.weighted_linear_matroid_parity`](https://github.com/tomabou/math/blob/cb518560cf3931b19baabdc307563e84492b56a8/weighted-linear-matroid-parity-nr53/NR53/Main.lean#L32)

### [NR15](../weighted-linear-matroid-parity-nr15/) · Weighted Linear Matroid Parity in Deterministic $\widetilde{O}_{\varepsilon}(nr^{3/2+\varepsilon}\log(2+W))$ Time

For the same problem as [00763](https://hexagonmath.org/2701.00763), NR15 lowers the row exponent from $5/3+\varepsilon$ to $3/2+\varepsilon$. It adapts a recursive idea Matoya first developed for [delta-matroid intersection by scaling](https://hexagonmath.org/2701.00775). Each call on a smaller weighted instance processes one digit. Only the outer loop scans the digits of the input weights, so the bound has one factor of $\log(2+W)$.

[PDF](../weighted-linear-matroid-parity-nr15/paper/main.pdf) · [TeX](../weighted-linear-matroid-parity-nr15/paper/main.tex) · [日本語 PDF](../weighted-linear-matroid-parity-nr15/paper/main-ja.pdf) · [日本語 TeX](../weighted-linear-matroid-parity-nr15/paper/main-ja.tex) · [Proof guide](../weighted-linear-matroid-parity-nr15/paper/README.md) · [`NR15.weighted_linear_matroid_parity_elementary`](../weighted-linear-matroid-parity-nr15/Elementary15.lean#L21)

## Delta-matroid intersection

### [2612.04675](https://hexagonmath.org/2612.04675) · A Deterministic Strongly Polynomial Algorithm for Weighted Linear Delta-Matroid Intersection

[Fast Witness Recovery](https://hexagonmath.org/2612.09200v1) allows a nonzero diagonal in characteristic two and achieves a near-matrix-multiplication path bound for small integer weights in a nonuniform randomized model. Here alternating matrices admit a deterministic answer for weights in any ordered field, with a weight-independent operation count and an explicit space bound. Both methods return both private witnesses.

[PDF](../weighted-linear-delta-matroid-intersection/paper/paper.pdf) · [TeX](../weighted-linear-delta-matroid-intersection/paper/paper.tex) · [Guarantees and history](../weighted-linear-delta-matroid-intersection/paper/RECORD.md) · [`LDMI.weighted_ldmi`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-delta-matroid-intersection/LDMI/Main.lean#L22)

### [2612.09200](https://hexagonmath.org/2612.09200) · Fast Witness Recovery for Weighted Linear Delta-Matroid Intersection

The [deterministic algorithm](https://hexagonmath.org/2612.04675v2) handles ordered-field weights and alternating matrices in $O(m^5)$ operations and $O(m^3)$ words, counting private indices and one extra index in $m$. The randomized method here allows a nonzero diagonal in characteristic two and a near-matrix-multiplication path bound for small integer weights. A single failure cannot certify infeasibility.

[PDF](../deltamatroid-intersection/paper/main.pdf) · [TeX](../deltamatroid-intersection/paper/main.tex) · [Guarantees and history](../deltamatroid-intersection/paper/RECORD.md) · [`Delta.weighted_delta_intersection`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/deltamatroid-intersection/Delta/Main.lean#L50)

### [2701.00775](https://hexagonmath.org/2701.00775) · Weighted Linear Delta-Matroid Intersection in Deterministic $O_\varepsilon(N^{5/2+\varepsilon}\log(2+W))$ Time

[04675](https://hexagonmath.org/2612.04675) gives a deterministic $O(N^5)$ bound for weights in an ordered field. For signed integers of magnitude at most $W$, processing one digit at a time gives $O_\varepsilon(N^{5/2+\varepsilon}\log(2+W))$ operations for fixed $\varepsilon>0$. The algorithm returns an optimum with both private completions or reports infeasibility.

[PDF](../weighted-linear-delta-matroid-intersection-scaling/paper/main.pdf) · [TeX](../weighted-linear-delta-matroid-intersection-scaling/paper/main.tex) · [Paper guide](../weighted-linear-delta-matroid-intersection-scaling/paper/README.md) · [`FastLDMI.weighted_linear_delta_matroid_intersection`](https://github.com/tomabou/math/blob/54320a0b7a34901d3be7f646c8bdbd3a126a2b12/weighted-linear-delta-matroid-intersection-scaling/FastLDMI/Main.lean#L54)

## Edmonds' problem

### [2612.09001](https://hexagonmath.org/2612.09001) · A Deterministic Algorithm for Edmonds' Problem with Coefficients of Rank at Most Two

This algorithm takes explicit coefficient matrices and returns a rank, a minor and a witnessing point. [2612.12918](https://hexagonmath.org/2612.12918) gives a subcubic bound for factored rank-two inputs, with an extra scan for dense matrices. [2612.09187](https://hexagonmath.org/2612.09187) computes the rank for any fixed coefficient rank bound, with a polynomial depending on that bound.

[PDF](../edmonds-2r/paper/main.pdf) · [TeX](../edmonds-2r/paper/main.tex) · [Guarantees and history](../edmonds-2r/paper/RECORD.md) · [`SymbolicRank.edmonds_rank_two`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/edmonds-2r/lean/Edmonds.lean#L75)

### [2612.09187](https://hexagonmath.org/2612.09187) · A Deterministic Polynomial-Time Algorithm for Edmonds' Problem with Bounded Coefficient Rank

For any fixed coefficient rank bound, this paper returns the commutative rank. At rank bound two, [2612.09001](https://hexagonmath.org/2612.09001) and [2612.12918](https://hexagonmath.org/2612.12918) also recover a point and a minor. On square inputs [2612.10471](https://hexagonmath.org/2612.10471) instead optimizes the weight of a determinant monomial.

[PDF](../edmonds-coefficient-rank/paper/main.pdf) · [TeX](../edmonds-coefficient-rank/paper/main.tex) · [Guarantees and history](../edmonds-coefficient-rank/paper/RECORD.md) · [`BoundedRank.fixed_coefficient_rank`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/edmonds-coefficient-rank/Main.lean#L59)

### [2612.10471](https://hexagonmath.org/2612.10471) · A Strongly Polynomial Algorithm for Weighted Edmonds' Problem with Bounded Coefficient Rank

This paper optimizes signed integer weights of determinant monomials in a square pencil. At zero weights it tests whether the matrix has full rank. [2612.09187](https://hexagonmath.org/2612.09187) also handles rectangular inputs and computes the rank even in the singular case. [2612.12918](https://hexagonmath.org/2612.12918) recovers a point and a minor for coefficient ranks at most two.

[PDF](../weighted-edmonds/paper/main.pdf) · [TeX](../weighted-edmonds/paper/main.tex) · [Guarantees and history](../weighted-edmonds/paper/RECORD.md) · [`WeightedEdmonds.strong_degree`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-edmonds/WeightedEdmonds.lean#L20)

### [2612.12918](https://hexagonmath.org/2612.12918) · A Deterministic Subcubic Algorithm for Edmonds' Problem with Rank-Two Coefficients

This paper speeds up rank and witness recovery for factored rank-two inputs. For the explicit matrices of [2612.09001](https://hexagonmath.org/2612.09001), reading and factoring the coefficients can cost cubic time. [2612.09187](https://hexagonmath.org/2612.09187) allows any fixed rank bound. [2612.10471](https://hexagonmath.org/2612.10471) optimizes the weight of a determinant monomial, a different objective from lexicographic support recovery.

[PDF](../rank2-edmonds/paper/main.pdf) · [TeX](../rank2-edmonds/paper/main.tex) · [Guarantees and history](../rank2-edmonds/paper/RECORD.md) · [`Rank2.compiled`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/rank2-edmonds/Rank2/Compiled.lean#L24)

## Polynomial identity testing

### [2612.13433](https://hexagonmath.org/2612.13433) · Deterministic Identity Testing for Fixed Sums of Determinants with Bounded Coefficient Rank

Two determinants can differ by $-x_1x_2x_3$ and still agree at every point with a zero coordinate. Figure 1 shows how shifting the center lets a single coordinate change reveal the difference. Using the common center theorem from [09187](https://hexagonmath.org/2612.09187), the algorithm tests a weighted sum over any field in deterministic polynomial time for a fixed number of determinants and a fixed bound on the rank of each variable coefficient matrix.

[PDF](../determinant-sum-pit/paper/main.pdf) · [TeX](../determinant-sum-pit/paper/main.tex) · [日本語 PDF](../determinant-sum-pit/paper/main-ja.pdf) · [日本語 TeX](../determinant-sum-pit/paper/main-ja.tex) · [Guarantees and history](../determinant-sum-pit/paper/RECORD.md) · [`BoundedRank.fixed_sum_pit`](https://github.com/tomabou/math/blob/03a08dc173b9beb14ae26e0dd7b71c84de6d29e5/determinant-sum-pit/DetSumPIT.lean#L48)
