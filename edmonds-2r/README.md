# A Deterministic Algorithm for Edmonds' Problem with Coefficients of Rank at Most Two

[All papers](../README.md) · Run project commands from `edmonds-2r/`.

**Kazuki Matoya** · `tomabou/math/edmonds-2r` · [Paper (PDF)](paper/main.pdf) · [Lean theorem](lean/Edmonds.lean) · [LaTeX source](paper/main.tex) · [Cite the software](CITATION.cff) · [日本語](README.ja.md)

[Hexagon 2612.09001](https://hexagonmath.org/2612.09001) · [Guarantees and revision history](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [Compare all 16 papers](../hexagon/README.md)

The [Japanese translation](paper/intro-ja.md) covers pages 1–6 of [Hexagon 2612.09001v2](https://hexagonmath.org/2612.09001v2) and retains that edition's numbering.

The algorithm computes the rank of an affine matrix over the rational function field of independent commuting variables. The input has the form

$$
A(x)=A_0+\sum_{i=1}^{m}x_i A_i,\qquad
A_i\in\mathbb F^{n\times p},\qquad
\operatorname{rank} A_i\le 2\quad(1\le i\le m).
$$

The constant matrix $A_0$ is arbitrary. The coefficient matrices may be rectangular or nonsymmetric, and their row and column spaces may overlap freely. For a square matrix, testing whether the computed rank is full decides whether its determinant is a nonzero polynomial.

## What Lean proves

The main result is [`SymbolicRank.edmonds_rank_two`](lean/Edmonds.lean). It identifies [three fixed, executable commands](lean/RPrograms.lean) before quantifying over the dimensions, field and input. The only matrix promise is the rank bound on $A_1,\ldots,A_m$. The theorem includes empty matrices and $m=0$.

For each admissible input, the same execution terminates with legal scalar reads and divisions, returns the commutative rank $r$, and meets a polynomial instruction bound. The other outputs give $r$ row indices, $r$ column indices and one label for each variable. At the point specified by these labels the matrix has rank $r$ and the indicated minor is nonzero. The minor certifies the lower bound. The proof that the search can stop gives the upper bound.

Put $N=m+n+p+1$ and $W=N^4+np(1+\min(n,p))(m+1)^{11}$.

| Command | Input beyond the dimensions and matrices | Values of a witness coordinate | Instruction bound |
| --- | --- | --- | --- |
| `overQ` | None over $\mathbb Q$ | $0,1,2$ | $O(W)$ |
| `withGrid` | $32(m+2)^3$ distinct elements of the field | First three grid elements | $O(W)$ |
| `anyField` | None over any field with arithmetic and zero tests | $1,u,u^2$ in $\mathbb F(u)$ | $O(WN^{141})$ |

These bounds imply $O(N^{14})$ and $O(N^{155})$, respectively. The first two also give $O((n+1)^{25})$ if $p=n$ and $m\le n^2$. The general algorithm computes the symbolic rank over the original field. It simulates the extension using base-field operations. Its dense coefficient tables make the universal bound impractical even on tiny examples.

Over $\mathbb Q$, let $\ell$ be the maximum binary size of an input fraction. With $D=(\ell+1)10^{64}N^{47}$, each reduced scalar has at most $2D+3$ bits. The proof covers unreduced integer products, numerators, denominators and Euclidean reduction on the executed path.

See the [guide to the formalization](lean/README.md) for the exact inequalities, cost semantics, proof dependencies and a Lean example. The theorem concerns high-level pseudocode with unit-cost arithmetic, comparisons and single-cell accesses. The paper also gives a bit-time argument. Native execution times, machine layouts and the [independent Python implementation](rank2.py) are outside the formal statement.

## Recheck the proof

Install [elan](https://github.com/leanprover/elan), Git and Bash. The [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json) pin Lean 4.28.0 and mathlib v4.28.0. The first run needs network access. From the project directory run

```sh
cd lean
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe cache get \
  $(grep -h '^import Mathlib\.' *.lean | cut -d' ' -f2 | sort -u)
bash recheck.sh
```

[`recheck.sh`](lean/recheck.sh) builds with warnings as errors, replays all 176 project modules with `leanchecker`, reports the main theorem's axioms and runs ten execution checks. For proof checking alone, `lake build Edmonds` builds the theorem and its dependencies. The script defaults to two Lean workers. Use `LEAN_NUM_THREADS=1 bash recheck.sh` to reduce peak memory. The [verification log](lean/verification.log) records a clean project build using the pinned dependencies. The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

## How this answers the read-twice question

[Edmonds (1967, p. 244)](https://doi.org/10.6028/jres.071B.033) asked for an efficient rank algorithm when the same indeterminate can occupy several positions. A specific case was listed as open by [Aravind and Joglekar (2015, §5)](https://arxiv.org/pdf/1508.06511v1#page=12). Can one decide deterministically in polynomial time whether a square matrix has identically zero determinant when each entry is a field constant or a variable and each variable occurs at most twice?

In such a *read-twice* matrix, every variable coefficient has at most two nonzero entries, hence rank at most two. The algorithm tests whether the commutative rank is smaller than the order of the matrix. It also handles dense coefficients of rank two. The paper shows how to convert these to the read-twice form by adding at most $4m$ rows and columns while preserving the determinant in the square case. This theorem assumes coefficient rank at most two. A [separate paper](https://hexagonmath.org/2612.09187) computes the rank for any fixed coefficient rank bound.

## Run the Python implementation

Run these commands from the project directory with Python 3.10 or newer. The rational examples only need the standard library.

```sh
python rank2.py --stdlib triangle.json
python rank2.py --stdlib --no-shortcuts chain7.json
python verify.py --stdlib
```

- [triangle.json](triangle.json) gives a $3\times3$ alternating matrix of commutative rank 2.
- [chain7.json](chain7.json) starts at rank 14 and finishes at 15. Setting any of its seven variables to zero makes the determinant vanish identically. The search changes its base point twice, recorded as `counts.graph_grows`, before finding the rank increase. `--no-shortcuts` disables optional early zero tests.
- [verify.py](verify.py) checks small inputs by expanding minors as sums over permutations. The standard-library run covers 40 inputs and additional structured cases.

### Why the graph matters

The seven-variable example explains why testing only small sets of variables at the origin can miss a rank increase. At a numerical pivot, the algorithm searches for a nonzero entry of the Schur complement. Once all input and output blocks for that entry are active, it tests restrictions to at most five variables. If all these restrictions vanish but the full entry is nonzero, some change of at most three coordinates reveals a new directed edge in a graph of interactions between blocks. The move preserves existing edges. After at most $m(m-1)$ such moves, the search either finds a witness or certifies that the entry vanishes identically.

### Check the seven-variable example independently

The optional [symbolic check](scripts/check_walkthrough.py) reads `chain7.json` directly and uses SymPy to compute the determinant and the interactions along two different sequences of moves. Run it from the project directory with Python assertions enabled. The solver and its regular tests run independently of SymPy.

```sh
python -m pip install sympy==1.14.0
python scripts/check_walkthrough.py
```

The determinant is $-(x_1\cdots x_7)^2$. Figure 1 moves coordinates 2 and 3, adding one edge at each step. The alternative value $x_3=-1$ shows how a move could erase an old edge. The Python solver tries supports in index order, so its first two moves set $x_1=x_2=1$. Along both paths the rank stays at 14 and the number of coordinates still needed drops from seven to six and then to five. The all-ones point has rank 15.

### Supply a matrix

Pass a JSON file as the final argument, or omit it to read standard input. For example, the matrix with diagonal entries $x$ and $1+x$ has input

```json
{
  "A0": [[0, 0], [0, 1]],
  "terms": [[[1, 0], [0, 1]]]
}
```

Each element of `terms` is the coefficient of one variable, in order. All matrices must have the same positive numbers of rows and columns. Use integers or strings such as `"2/3"` for exact entries. The optional `prime` field selects a prime characteristic, in which every denominator must be invertible.

| Output | Meaning |
| --- | --- |
| `rank` | Commutative rank over the rational function field |
| `rows`, `columns` | Zero-based indices of the witnessing minor |
| `assignment` | One value per variable, in the order of `terms` |
| `rank_history` | Successive numerical ranks |
| `counts` | Counters for the search steps taken |

### Finite fields and full tests

Install the optional [python-flint dependency](requirements.txt) in a virtual environment. It also speeds up rational arithmetic.

```sh
python -m pip install -r requirements.txt
python rank2.py extension.json
python verify.py --full --report my-results.json
diff -u verification.json my-results.json
```

[extension.json](extension.json) adds `"prime": 2` to the diagonal example. Its determinant $x(x+1)$ vanishes at both elements of $\mathbb F_2$ but is a nonzero polynomial. The symbolic rank is 2. The program may use an extension even when a base-field witness exists. In positive characteristic, `modulus_coefficients` and each element of `assignment` list coefficients in ascending powers of the extension generator.

The [recorded test report](verification.json) covers the same 400 small inputs in each of characteristics 0, 2, 3, 5 and 101, plus structured tests from [examples.py](examples.py). Only the input generator uses pseudorandomness. Run the tests with Python assertions enabled.

## Check file integrity

From an unmodified copy of this repository, run `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS. The list covers all distributed files except the checksum list itself.

## Rebuild the paper

From the project directory, with a TeX Live installation including pdfLaTeX and TikZ, run pdfLaTeX three times to resolve cross-references. The separate output directory preserves the distributed PDF.

```sh
mkdir -p .build
cd paper
pdflatex -no-shell-escape -halt-on-error -output-directory=../.build main.tex
pdflatex -no-shell-escape -halt-on-error -output-directory=../.build main.tex
pdflatex -no-shell-escape -halt-on-error -output-directory=../.build main.tex
```

The result is `.build/main.pdf` relative to the project directory.
