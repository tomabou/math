# Comparing input assumptions, guarantees and cost models

[Reading paths](README.md) · [日本語](README.ja.md)

Notation is local to each paper. The models count different operations. Read the input and output rows before comparing exponents. Expected work is listed only where the result uses an expectation. The verification guides link each formal statement and its scope.

## Linear matroid intersection

### [2612.04348](https://hexagonmath.org/2612.04348) · Weighted Linear Matroid Intersection on a Word RAM

| Question | Result |
|---|---|
| Input representation | Two full-row-rank $r\times N$ matrices with $1\le r\le N$ |
| Field and weights | Fixed finite field $F$. Signed integer weights of magnitude at most $(N+2)^d$ for a fixed nonnegative integer $d$ |
| Output | A heaviest common basis in the original labels or a report of infeasibility |
| Randomness and guarantee | Deterministic |
| Cost model | Scalar word RAM including movement, retries and control flow |
| Worst-case work | $O_{F,d,\varepsilon}(Nr^{3/2+\varepsilon})$ instructions for fixed $\varepsilon>0$ |
| Bit lengths and space | Logarithmic word length |

[Theorem 1 and verification scope](../weighted-linear-matroid-intersection/paper/RECORD.md) · [`WMI.deterministic_word_ram`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-matroid-intersection/WMI/DeterministicWordRAM.lean#L18)

### [2612.05444](https://hexagonmath.org/2612.05444) · Las Vegas Weighted Linear Matroid Intersection

| Question | Result |
|---|---|
| Input representation | Two $r\times n$ matrices on common column labels |
| Field and weights | Any common field with exact zero tests. Signed real weights |
| Output | A heaviest common basis of size $r$ or infeasibility, a heaviest maximum-size common independent set, and a heaviest unrestricted one |
| Randomness and guarantee | Las Vegas. All answers are exact on every tape. Ties may be resolved differently |
| Cost model | Unit-cost arithmetic, comparisons and indexing |
| Worst-case work | $O(nr^3)$ for $n,r>0$ |
| Expected work | $O(nr^{3/2}\log^{O(1)}(2r))$ for $n,r>0$ |
| Bit lengths and space | Polynomial intermediate bit lengths for rational matrices and weights on every tape, including rejected trials (Theorem 1.2) |

[Theorems 1.1 and 1.2 and verification scope](../weighted-linear-matroid-intersection-nr32/paper/RECORD.md) · [`WLMI.uniform_rational`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-matroid-intersection-nr32/WLMI.lean#L120)

## Weighted matching

### [2612.05948](https://hexagonmath.org/2612.05948) · Weighted Bipartite Matching

| Question | Result |
|---|---|
| Input representation | Bipartite graph with $n$ vertices and $m$ edge records |
| Field and weights | Arbitrary real weights |
| Output | A minimum-cost perfect matching or infeasibility, plus a maximum-weight matching of unrestricted size |
| Randomness and guarantee | Deterministic |
| Cost model | Unit-cost arithmetic and comparisons |
| Worst-case work | $O(1+m\sqrt n)$ |
| Bit lengths and space | Polynomial rational bit lengths with initially blank working memory |

[Theorem 1 and verification scope](../weighted-bipartite-matching/paper/RECORD.md) · [`WM.weighted_bipartite_matching_full`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-bipartite-matching/BitBound/Main.lean#L42)

### [2612.06996](https://hexagonmath.org/2612.06996) · Weighted Bipartite Matching by Binary Isolation

| Question | Result |
|---|---|
| Input representation | Bipartite graph given by $m$ edge records |
| Field and weights | Arbitrary real weights |
| Output | A minimum-cost perfect matching or infeasibility, plus a maximum-weight matching of unrestricted size |
| Randomness and guarantee | Deterministic. A program for each fixed $\varepsilon>0$ |
| Cost model | Unit-cost arithmetic, comparisons and data access |
| Worst-case work | $O_\varepsilon(1+m^{1+\varepsilon})$. The choice of program depends on $\varepsilon$ |
| Bit lengths and space | For rational input of length $B$, $O_\varepsilon((B+1)^{10})$ bits per trace entry, $O_\varepsilon((B+1)^{11})$ in total, with repetitions |

[Theorem 1 and verification scope](../weighted-bipartite-matching-near-linear/paper/RECORD.md) · [`WM.weighted_bipartite_matching_strong`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-bipartite-matching-near-linear/BinaryNear/Main.lean#L312)

### [2612.09194](https://hexagonmath.org/2612.09194) · Weighted Matching in General Graphs

| Question | Result |
|---|---|
| Input representation | General graph with $n$ vertices and $m$ edge records |
| Field and weights | Arbitrary real weights |
| Output | A maximum-weight matching and a minimum-cost perfect matching or a report that no perfect matching exists |
| Randomness and guarantee | Las Vegas. Every random tape gives correct answers. Fix $\varepsilon>0$ |
| Cost model | Unit-cost arithmetic and comparisons |
| Worst-case work | $O_\varepsilon(1+mn^{1+\varepsilon})$ on every tape |
| Expected work | $O_\varepsilon(1+mn^{1/2+\varepsilon})$ |
| Bit lengths and space | For rational input of length $B$, $O_\varepsilon((B+1)^{19})$ bits per trace entry, $O_\varepsilon((B+1)^{21})$ in total, with repetitions |

[Theorem 1 and verification scope](../weighted-matching/paper/RECORD.md) · [`GM.main`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-matching/GeneralMatching/Main.lean#L37)

### [2701.00570](https://hexagonmath.org/2701.00570) · [Finding Pfaffian Orientations in Polynomial Time](../pfaffian-recognition/)

| Question | Result |
|---|---|
| Input representation | Explicit finite simple graph with $n$ vertices and $m$ edges |
| Output | A Pfaffian orientation or a report that none exists. If the graph has no perfect matching, every orientation qualifies |
| Randomness and guarantee | Deterministic decision and construction |
| Worst-case work | Polynomial bit complexity. At most $m+2$ equations over the two-element field suffice |

[Theorem 1 and verification scope](../pfaffian-recognition/paper/RECORD.md) · [`Pfaffian.pfaffian_recognition_in_p`](https://github.com/tomabou/math/blob/8b56052b7c97f34f34882b74042a18db7626b1a9/pfaffian-recognition/PfaffianRecognition/Main.lean#L120)

## Directed graphs

### [2701.01213](https://hexagonmath.org/2701.01213) · [A Deterministic Polynomial-Time Algorithm for the Shortest Even Directed Cycle](../shortest-even-directed-cycle/)

**Input and output.** Given an n × n Boolean adjacency matrix, the algorithm returns the edge set of a shortest simple even directed cycle as a Boolean matrix, or the all-false matrix if none exists.

**Cost.** A fixed power of $(n+2)$ bounds both the operation count and intermediate bit lengths in the same deterministic execution. The result gives no practical exponent.

[Paper](../shortest-even-directed-cycle/paper/main.pdf) · [SEDC.shortest_even_directed_cycle](https://github.com/tomabou/math/blob/fcd490c358f38d28a2af28a7f5563c3da3c639f1/shortest-even-directed-cycle/SEDC.lean#L25) · [Verification](../shortest-even-directed-cycle/docs/Verification.md)

## Matroid parity

### [2612.04817](https://hexagonmath.org/2612.04817) · Linear Matroid Parity over Arbitrary Fields

| Question | Result |
|---|---|
| Input representation | A full-row-rank $r\times M$ matrix, $r\ge1$, with $M=2n$ paired columns |
| Field and weights | A fixed field $F$. Unweighted |
| Output | A largest collection of pairs whose columns are jointly independent |
| Randomness and guarantee | Deterministic for fixed $\varepsilon>0$ |
| Cost model | Exact unit-cost field arithmetic, equality tests and data access |
| Worst-case work | $O_{F,\varepsilon}(Mr^{3/2+\varepsilon}+M\sqrt r\log_2 n)$. For a fixed finite field with an enumeration (Theorem 1.2), $O_{F,\varepsilon}(Mr^{3/2+\varepsilon})$ for all widths |
| Bit lengths and space | The operation bounds do not give a bit or total workspace bound |

[Theorem 1.1 and verification scope](../linear-matroid-parity/paper/RECORD.md) · [`UMP.any_field_core`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/linear-matroid-parity/UMP/UnitDeterministic.lean#L118)

### [2612.10384](https://hexagonmath.org/2612.10384) · Graphic Matroid Parity

| Question | Result |
|---|---|
| Input representation | Endpoints of $m$ edge pairs on $n\ge1$ vertices of an undirected multigraph |
| Field and weights | Unweighted graph. No matrix input |
| Output | A maximum number of pairs whose union is a forest |
| Randomness and guarantee | Deterministic |
| Cost model | Unit-cost arithmetic and comparisons |
| Worst-case work | $O(n+m\sqrt n\log(2n))$ for all densities |
| Bit lengths and space | The bound counts scalar operations |

[Theorem 1.1 and verification scope](../graphic-matroid-parity/paper/RECORD.md) · [`GMP.main`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/graphic-matroid-parity/GMP.lean#L70)

### [2612.13268](https://hexagonmath.org/2612.13268) · Weighted Linear Matroid Parity

| Question | Result |
|---|---|
| Input representation | A full-row-rank $m\times n$ matrix with $n/2$ prescribed column pairs. The arithmetic bound assumes $m>0$ |
| Field and weights | Any field with exact equality. Prices in a linearly ordered abelian group with a positive unit and exact halving. The word bound fixes a finite field $F$ and signed integer weights of magnitude at most $(n+2)^d$ for a fixed integer $d\ge0$ |
| Output | A minimum-weight basis made of whole pairs or infeasibility. The word bound includes zero rows with the empty answer |
| Randomness and guarantee | Deterministic for fixed $\varepsilon>0$ |
| Cost model | Exact arithmetic RAM or a scalar RAM with logarithmic words |
| Worst-case work | $O_\varepsilon(mn^{5/2+\varepsilon})$ arithmetic RAM instructions (Theorem 1.1). $O_{F,d,\varepsilon}(\max(1,m)\max(1,n)^{5/2+\varepsilon})$ word RAM instructions (Theorem 1.2) |
| Bit lengths and space | The arithmetic result gives no general bit bound over the rationals |

[Theorem 1.1 and verification scope](../weighted-linear-matroid-parity/paper/RECORD.md) · [`WeightedLinearMatroidParity.timeBound`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-linear-matroid-parity/Lean/PortEpochWeightedParityMain.lean#L9)

### [2701.00763](https://hexagonmath.org/2701.00763) · Maximum-Weight Independent Pairs with Integer Weights

| Question | Result |
|---|---|
| Input representation | An $r\times n$ matrix with $n=2p$ columns in $p$ pairs. Rows may be dependent |
| Field and weights | Any fixed field $F$ with exact equality. Signed integer pair weights of magnitude at most $W$ |
| Output | A maximum-weight collection of pairs whose columns are jointly independent, indexed by the original pair labels. A spanning set is optional |
| Randomness and guarantee | Deterministic for fixed $\varepsilon>0$. The program obtains the weight scale from the input |
| Cost model | Unit-cost arithmetic, comparisons and single-cell accesses |
| Worst-case work | $\widetilde O_{F,\varepsilon}(nr^{5/3+\varepsilon}\log(W+2))$ for positive dimensions. The hidden logarithms depend only on $n,r$. A zero dimension takes constant time |
| Bit lengths and space | The bound counts operations. It gives no bit-complexity or word RAM bound |

[Theorem and model](../weighted-linear-matroid-parity-nr53/README.md#the-theorem) · [Verification](../weighted-linear-matroid-parity-nr53/VERIFICATION.md) · [`NR53.weighted_linear_matroid_parity`](https://github.com/tomabou/math/blob/cb518560cf3931b19baabdc307563e84492b56a8/weighted-linear-matroid-parity-nr53/NR53/Main.lean#L32)

### [NR15](../weighted-linear-matroid-parity-nr15/) · Weighted Linear Matroid Parity with Row Exponent $3/2+\varepsilon$

| Question | Result |
|---|---|
| Input representation | An $r\times n$ matrix with $n=2p$ columns in $p$ prescribed pairs. Rows may be dependent |
| Field and weights | An arbitrary field with exact equality. The pair weights are signed integers of magnitude at most $W$ |
| Output | A maximum-weight set of original pairs whose columns are jointly independent. The empty set is allowed |
| Randomness and guarantee | Deterministic for each fixed $\varepsilon>0$. The algorithm computes the weight scale from the input |
| Cost model | Unit-cost field operations and zero tests, arithmetic and comparisons on weights and prices, index operations and single-cell accesses |
| Worst-case work | $\widetilde{O}_{\varepsilon}(nr^{3/2+\varepsilon}\log(2+W))$ for $r,n>0$, with only dimension logarithms suppressed. The paper gives constants uniform over fields. The Lean statement fixes the field before choosing the program and constants. A zero dimension takes constant time |
| Bit lengths and space | The operation count gives no bit-complexity or space bound |

[Proof guide](../weighted-linear-matroid-parity-nr15/paper/README.md) · [Verification](../weighted-linear-matroid-parity-nr15/VERIFICATION.md) · [`NR15.weighted_linear_matroid_parity_elementary`](../weighted-linear-matroid-parity-nr15/Elementary15.lean#L21)

## Delta-matroid intersection

### [2612.04675](https://hexagonmath.org/2612.04675) · Deterministic Weighted Linear Delta-Matroid Intersection

| Question | Result |
|---|---|
| Input representation | Two twisted projections of alternating matrices. $N=1+n+x+y$ counts the public and both private dimensions plus one |
| Field and weights | One common field, including characteristic two. Weights in a possibly different ordered field |
| Output | A heaviest common feasible set with both projection witnesses or infeasibility |
| Randomness and guarantee | Deterministic |
| Cost model | Unit-cost arithmetic, comparisons and array operations |
| Worst-case work | $O(N^5)$ independently of weight magnitudes |
| Bit lengths and space | $O(N^3)$ words including the input. General bit complexity is outside the claim |

[Theorem 1.1 and verification scope](../weighted-linear-delta-matroid-intersection/paper/RECORD.md) · [`LDMI.weighted_ldmi`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/weighted-linear-delta-matroid-intersection/LDMI/Main.lean#L22)

### [2612.09200](https://hexagonmath.org/2612.09200) · Witness Recovery for Linear Delta-Matroid Intersection

| Question | Result |
|---|---|
| Input representation | Two linear delta-matroids on $N>0$ elements. For projections include both private dimensions and the additional index |
| Field and weights | Any common field. Signed integer weights |
| Output | An optimal common feasible set with high probability when one exists, with both witnesses for projections |
| Randomness and guarantee | Every returned set is feasible. A single failure leaves feasibility undecided |
| Cost model | Nonuniform unit-cost arithmetic and comparisons. Square multiplication costs $O(b^\omega)$, $\omega\ge2$ |
| Worst-case work | $\widetilde O(N^{\omega-1}(N+\sum_e \lvert w_e\rvert))$ per tape |
| Bit lengths and space | The cost depends on weight magnitudes. No general bit bound is inferred |

[Theorem 1 and verification scope](../deltamatroid-intersection/paper/RECORD.md) · [`Delta.weighted_delta_intersection`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/deltamatroid-intersection/Delta/Main.lean#L50)

### [2701.00775](https://hexagonmath.org/2701.00775) · Weighted Linear Delta-Matroid Intersection with Integer Weights

| Question | Result |
|---|---|
| Input representation | Two twisted projections of skew-symmetric matrices. $N$ is one plus the number of shared elements and both private set sizes combined |
| Field and weights | Any common field, including characteristic two. Signed integer weights of magnitude at most $W$ |
| Output | A maximum-weight common feasible set and both private completions, or a report of infeasibility |
| Randomness and guarantee | Deterministic for each fixed $\varepsilon>0$ |
| Cost model | Unit-cost field operations, arithmetic, comparisons, indexing and single-cell accesses |
| Worst-case work | $O_\varepsilon(N^{5/2+\varepsilon}\log(2+W))$ operations |
| Bit lengths and space | No bit-complexity or memory bound is claimed |

[Verification](../weighted-linear-delta-matroid-intersection-scaling/VERIFICATION.md) · [`FastLDMI.weighted_linear_delta_matroid_intersection`](https://github.com/tomabou/math/blob/54320a0b7a34901d3be7f646c8bdbd3a126a2b12/weighted-linear-delta-matroid-intersection-scaling/FastLDMI/Main.lean#L54)

## Edmonds' problem

### [2612.09001](https://hexagonmath.org/2612.09001) · Edmonds' Problem with Coefficient Rank at Most Two

| Question | Result |
|---|---|
| Input representation | Explicit $n\times p$ affine matrix with $m$ variables. Variable coefficients have rank at most two. $N=1+n+p+m$ |
| Field and weights | Any field. The constant matrix is unrestricted |
| Output | Commutative rank, a minor of that order and an assignment making it nonzero, over an extension if needed |
| Randomness and guarantee | Deterministic |
| Cost model | Instruction count for the specified commands |
| Worst-case work | $O(N^{14})$ with a grid of $32(m+2)^3$ distinct elements or over the rationals. $O(N^{155})$ over arbitrary fields without a grid |
| Bit lengths and space | Intermediate sizes for the rational command are formalized. The Turing-machine analysis is separate |

[Theorem 1 and verification scope](../edmonds-2r/paper/RECORD.md) · [`SymbolicRank.edmonds_rank_two`](https://github.com/tomabou/math/blob/c3d168765d78454c491ab5cd581886c3f1e038ca/edmonds-2r/lean/Edmonds.lean#L75)

### [2612.09187](https://hexagonmath.org/2612.09187) · Edmonds' Problem with Bounded Coefficient Rank

| Question | Result |
|---|---|
| Input representation | Rectangular affine matrix. Variable coefficients have rank at most a fixed $d$ |
| Field and weights | Any field. The constant matrix is unrestricted |
| Output | Commutative rank, hence also a determinant identity test for square matrices |
| Randomness and guarantee | Deterministic. Both the test family and the polynomial can depend on $d$ |
| Cost model | Arithmetic operations, indexing and array access. A separate binary model covers rational inputs |
| Worst-case work | Polynomial for fixed $d$. The local search from the chosen center changes fewer than $L(d)$ coordinates |
| Bit lengths and space | Polynomial intermediate lengths and binary arithmetic cost over the rationals for fixed $d$ |

[Theorem 1 and verification scope](../edmonds-coefficient-rank/paper/RECORD.md) · [`BoundedRank.fixed_coefficient_rank`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/edmonds-coefficient-rank/Main.lean#L59)

### [2612.10471](https://hexagonmath.org/2612.10471) · Weighted Edmonds' Problem

| Question | Result |
|---|---|
| Input representation | $n\times n$ affine matrix with $m$ variables. Variable coefficients have rank at most a fixed $d$ |
| Field and weights | Any field. Signed integer variable weights. The constant matrix is unrestricted |
| Output | Maximum weight of a nonzero determinant monomial or a separate flag if the determinant is identically zero. A separate theorem recovers an optimal exponent and an exposing vector |
| Randomness and guarantee | Deterministic. Existence of a finite program for each fixed $d$ |
| Cost model | Elementary operations independent of the weight magnitudes |
| Worst-case work | At most $(n+m+2)^{c_d}$ for the degree problem |
| Bit lengths and space | Polynomial rational intermediate bit lengths. The formalization gives no practical exponent or extracted solver |

[Theorem 1.1 and verification scope](../weighted-edmonds/paper/RECORD.md) · [`WeightedEdmonds.strong_degree`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/weighted-edmonds/WeightedEdmonds.lean#L20)

### [2612.12918](https://hexagonmath.org/2612.12918) · A Subcubic Algorithm for Edmonds' Problem

| Question | Result |
|---|---|
| Input representation | $n\times p$ affine matrix with $m$ rank-at-most-two variable coefficients in factored form. $N=1+n+p+m$ |
| Field and weights | Any field. The constant matrix is unrestricted |
| Output | Theorem 1.1(i) returns rank, a maximizing assignment and a minor. Part (ii) finds the lexicographically least rank-preserving support and can recover the assignment, minor, exponents and coefficient of a corresponding nonzero term. The uniform Lean theorem covers rank and support |
| Randomness and guarantee | Deterministic for fixed $\varepsilon>0$. No supplied grid |
| Cost model | Unit-cost arithmetic, comparisons, indexing and array operations |
| Worst-case work | Part (i) $O_\varepsilon(N^{2.995+\varepsilon})$, subcubic for $0<\varepsilon<0.005$. Part (ii) $O_\varepsilon(N^{3.5+\varepsilon})$. Dense input adds $O((1+m)np+N)$ and can require cubic work |
| Bit lengths and space | Polynomial intermediate bit lengths over the rationals for both uniform modes |

[Theorem 1.1 and verification scope](../rank2-edmonds/paper/RECORD.md) · [`Rank2.compiled`](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/rank2-edmonds/Rank2/Compiled.lean#L24)

## Polynomial identity testing

### [2612.13433](https://hexagonmath.org/2612.13433) · Identity Testing for a Fixed Sum of Determinants

| Question | Result |
|---|---|
| Input representation | A fixed number $s$ of square affine matrices of possibly different orders at most $m$, in $n$ shared commuting variables. Each variable coefficient matrix has rank at most a fixed $d$ |
| Field and weights | Any field $K$. The scalar weights and constant matrices are unrestricted |
| Output | $1$ if the weighted sum of determinants is the zero polynomial in $K[X_1,\ldots,X_n]$, and $0$ otherwise |
| Randomness and guarantee | Deterministic. The algorithm chooses evaluation points using the input matrices |
| Cost model | Scalar operations, zero tests, indexing, control and single-cell accesses. The general algorithm simulates $K(t)$ over $K$ |
| Worst-case work | Polynomial in $m+n$ for fixed $s,d$. The exponent and finite test families can depend on both parameters |
| Bit lengths and space | Over the rationals, inputs of at most $H$ bits per scalar give polynomial intermediate bit lengths in $m+n+H$, including unreduced pairs and gcd remainders |

[Theorem 1.1 and verification scope](../determinant-sum-pit/paper/RECORD.md) · [`BoundedRank.fixed_sum_pit`](https://github.com/tomabou/math/blob/03a08dc173b9beb14ae26e0dd7b71c84de6d29e5/determinant-sum-pit/DetSumPIT.lean#L48)
