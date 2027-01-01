# Finding Pfaffian Orientations in Polynomial Time

**Kazuki Matoya** · [Hexagon 2701.00570](https://hexagonmath.org/2701.00570) · Preprint of 1 January 2027 · Lean 4.28.0 · mathlib v4.28.0

The first Hexagon version appeared under the title *Pfaffian Recognition is in P*.

[Paper, 4 pages](paper/main.pdf) · [Single-file TeX](paper/main.tex) · [日本語版](paper/main-ja.pdf) · [日本語 README](README.ja.md) · [BibTeX](paper/citation.bib)

[Main theorem](PfaffianRecognition/Main.lean#L120) · [Verification](docs/Verification.md) · [Examples](scripts/Examples.lean) · [Paper record](paper/RECORD.md) · [論文と Lean の対応](docs/Lean-map-ja.md)

**Given a finite simple graph, a deterministic polynomial-time algorithm finds a Pfaffian orientation or reports that none exists.** An orientation is Pfaffian when all perfect matchings have the same sign in the Pfaffian expansion. An orientation then allows the number of perfect matchings to be recovered from a determinant.

[Kasteleyn (1963)](https://doi.org/10.1063/1.1703953) used Pfaffians to count perfect matchings on planar lattices. [Little (1973), Corollary 2](https://doi.org/10.4153/CJM-1973-077-1) gives a parity obstruction to the existence of a Pfaffian orientation. The six equations for $K_{3,3}$ on [page 1](paper/main.pdf#page=1) exhibit this obstruction. The [paper record](paper/RECORD.md) gives the historical sources and the precise results used in the proof.

## The reduction in one equation

A vector $u=(\lambda,s,b)$ encodes a switch for crossings, a common sign bit and one reversal bit per edge. Each perfect matching $M$ imposes one linear equation over the two-element field,

$$
r_M(u)=\lambda\,\operatorname{cr}(M)+s+\sum_{e\in M} b_e=0.
$$

We seek a solution with $\lambda=1$. There may be exponentially many equations. The wrong-sign polynomial of [Pant and Singh, Lemma 3.4](https://arxiv.org/pdf/2610.29817v2#page=9), with these coefficients, is a Tutte determinant times a square at every regular point. The square root after division by the determinant involves at most two entries of the inverse, each multiplied by an edge weight.

Take $A=T(a)^{-1}$ and $B=T(a+y)^{-1}$. Factor $T(y)=UX(y)V$ using two columns per edge, set $C=-VAU$ and write $R=(I-X(y)C)^{-1}X(y)$. The [weighted-column identity](PfaffianRecognition/Response.lean#L47) is

$$
B\,U X(a+y)=A U\bigl[X(a)+R(I+C X(a))\bigr].
$$

It includes the base weights $a$. The square root is therefore [quadratic in one response](PfaffianRecognition/Response.lean#L94) with block width two. [Matoya's common center theorem, Theorem 3](https://hexagonmath.org/pdf/2612.09187v3#page=6) gives a single polynomial-size set of evaluations for every $u$.

A failed test yields one violated equation by [deleting or forcing edges](PfaffianRecognition/Extract.lean#L142). Starting with the identity, [each update](PfaffianRecognition/Elimination.lean#L136) kills a nonzero column and fixes every solution. At most $m+2$ updates give a projection onto the solution space. A column with first bit one supplies the orientation.

## Verify

Use a checkout of [tomabou/math](https://github.com/tomabou/math) containing the three sibling directories shown below. Install [elan](https://github.com/leanprover/elan), Git and Bash. From the repository root run

~~~sh
cd pfaffian-recognition
bash scripts/verify.sh --cache
~~~

The script builds the project with warnings treated as errors, audits local declarations, checks examples and replays the local modules. Add `--fresh` to replay the full import closure from an empty kernel environment. A plain `lake build` suffices to compile the theorem.

| Directory | Role |
| --- | --- |
| [pfaffian-recognition](./) | Signs, Tutte identities, common grid, extraction, construction and uniform binary programs |
| [edmonds-coefficient-rank](../edmonds-coefficient-rank/) | Common center theorem, rank maximization, closed program model and arithmetic in a rational function field |
| [determinant-sum-pit](../determinant-sum-pit/) | Certified determinant evaluation and cost lemmas |

## What Lean proves

[`Pfaffian.pfaffian_recognition_in_p`](PfaffianRecognition/Main.lean#L120) fixes one plan, an initialization program, two finite instruction templates and one polynomial **before** the dimensions and edge list are supplied.

- [Input](PfaffianRecognition/Graph.lean) consists of explicitly listed vertices and pairs of vertex indices, in any edge order. The smaller endpoint comes first. Loops, reversed endpoint order and duplicates are rejected. [Every labelled simple graph has such an encoding](PfaffianRecognition/Matching.lean#L22).
- [Success](PfaffianRecognition/Answer.lean#L46) uses the ordinary sign of a permutation and the oriented edge factors. The formal matchings [correspond bijectively](PfaffianRecognition/Matching.lean#L80) to mathlib's perfect matchings. With no perfect matching, every orientation qualifies.
- [Generation](PfaffianRecognition/UniformProgram.lean#L65) produces the instruction trees of the closed programs, including literals, loop counts and address layouts. The [bound](PfaffianRecognition/Main.lean#L89) includes generation, initialization, execution, code size and counter bit lengths. Arithmetic over $\mathbb F_2(t)$ is implemented by operations on binary coefficient arrays.
- The paper explains the standard simulation on a Turing machine. The Lean theorem uses the repository's [closed program interpreter](../edmonds-coefficient-rank/ModelMachine.lean#L151). The finite test lists are fixed by an existence proof. The project supplies verified algorithms and bounds without extracting a practical solver or a numerical exponent.

See the [verification notes](docs/Verification.md) for the exact boundary, the source snapshot and how to inspect the proof. The [examples](scripts/Examples.lean) include $K_4$, a singular evaluation with a violated row, $K_{3,3}$, edgeless graphs and a malformed list.
