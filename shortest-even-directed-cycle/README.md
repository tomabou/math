# A Deterministic Polynomial-Time Algorithm for the Shortest Even Directed Cycle

**Kazuki Matoya** · [日本語](README.ja.md) · [Paper](paper/main.pdf) · [Single-file LaTeX](paper/main.tex) · [Japanese paper](paper/main-ja.pdf) · [Illustrated guide](paper/guide-ja.pdf) · [Page map](paper/README.md) · [Proof guide](docs/Lean-map.md) · [Verification](docs/Verification.md)

The [main Lean theorem](SEDC.lean) gives one deterministic high-level program for every finite directed graph. It returns the **edge set of a shortest even simple directed cycle** as a Boolean adjacency matrix. The all-false matrix means that no such cycle exists.

## What the theorem says

There are a fixed program `p` and a fixed natural number `c` such that for every order `n` and every Boolean matrix `G` of that order, the run of `p` on the pair `(n,G)` has all of the following properties.

- The returned matrix is exactly the moved edges of one allowed cyclic permutation of minimum positive even support size, or the empty matrix if there is no such permutation.
- Its chronological trace has at most `(n+2)^c` primitive events. Array reads, arithmetic, comparisons and control operations are charged in that trace.
- Every numerical operand and result, including integers, array lengths and indices, has at most `(n+2)^c` bits. The rational implementation counts the reduced numerator, its sign and the denominator. With dense input length $L=n^2+\lfloor\log_2 n\rfloor+1$ for $n>0$ and $L=1$ for $n=0$, the theorem also gives $(n+2)^c\le (L+2)^c$.
- The output and event count agree with the interpreter's output and time for every auxiliary size measure. The proof includes the safety of actual array reads and inversions.

The [independent statement using vertex lists](checks/Audit.lean) requires the vertices to be pairwise distinct and includes the arc from the last back to the first. It gives the bit bound directly in the dense input length. Opposite arcs give a cycle of length two. A directed triangle traversed twice is excluded. Loops and the empty input are covered.

The program existence proof uses fixed choices independent of the input. Its constants are large. There is no extracted production implementation or practical exponent.

## Checking the proof

Use Lean 4.28.0 and keep the sibling [weighted-edmonds](../weighted-edmonds) directory at the [pinned revision](https://github.com/tomabou/math/tree/927464a6a824f3e530491500d80ec5b12be2a3e4/weighted-edmonds). The new project imports the existing formalization through a local Lake dependency. The Mathlib revision and transitive packages are fixed in [lake-manifest.json](lake-manifest.json).

~~~sh
cd shortest-even-directed-cycle
lake build
bash scripts/verify.sh --replay
~~~

The [verification guide](docs/Verification.md) explains the standard audit, isolated recompilation and full replay. See the [verification record](docs/Validation.md) for the checked inputs and axiom reports.

## Proof outline

1. Count inversions modulo two to encode odd permutations. Use independent matrix variables to preserve distinct monomials. An allowed odd permutation has an even cycle among its disjoint factors.
2. Multiply the marked sum by a determinant of minimum weight zero. A complementary-minor identity expresses the result using two entries of a single adjugate.
3. At an invertible base point all adjugate entries on a block of `h` variables use the same small matrix. Any nonzero restriction admits such a point over the infinite working field. Collecting all coefficient products gives a description with `1+h²+(1+h)²(1+h²)²` parameters. The count is independent of the order of the graph.
4. Use the general common-center and search results of [weighted-edmonds](../weighted-edmonds). Initialize by varying the marked matrix and an inverse matrix independently. The program constructs the first center and its table from the dimension.
5. Apply binary scaling to compute the minimum. Pad the inputs to the length routine by isolated vertices. Delete edges one at a time when doing so preserves the minimum. Implement the working field by arrays of binary coefficients, then compile the scalar steps to rational arithmetic.

See the [English paper](paper/main.pdf) or the [full Japanese edition](paper/main-ja.pdf) for the reduction, the treatment of singular restrictions, the common-center hypotheses and the cost analysis.

## Citation

[Manuscript BibTeX](paper/citation.bib) · [Software metadata](CITATION.cff). The manuscript identifies the related work, reused arguments and use of OpenAI Codex.
