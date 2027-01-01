"""Deterministic commutative symbolic rank for coefficient matrices of rank <= 2.

All variables are independent and commuting. A constant matrix is unrestricted.
This is an exact reference implementation, separate from the Lean formalization.
See the paper for the three-mediator bound. No randomized rank tests.
Python 3.10+, pure stdlib over Q. Optional python-flint for speed / finite fields.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
import argparse
import json
import sys


def digits(a, p):
    """Little-endian base-p digits, also used as polynomial coefficients."""
    out = []
    while a:
        a, b = divmod(a, p)
        out.append(b)
    return out or [0]


class Field:
    """Distinct interpolation points, with a deterministic extension when needed."""
    def __init__(self, m, prime=0, *, fast=True):
        self.limit = 32 * (m + 2) ** 3
        self.prime = prime
        self.modulus = None
        if prime:
            from flint import fmpz, fmpz_mod_poly_ctx, fq_default_ctx
            if prime < 2 or not fmpz(prime).is_prime():
                raise ValueError("positive characteristic must be prime")
            d, q = 1, prime
            while q < self.limit:
                d, q = d + 1, q * prime
            R = fmpz_mod_poly_ctx(prime)
            for v in range(q):
                if d > 1 and v % prime == 0:
                    continue
                coeff = digits(v, prime)
                coeff += [0] * (d - len(coeff)) + [1]
                poly = R(coeff)
                if poly.is_irreducible():
                    self.modulus = coeff
                    break
            self.context = fq_default_ctx(modulus=poly, var="z")
            self.convert = self.context
        else:
            self.convert = Fraction
            if fast:
                try:
                    from flint import fmpq
                    self.convert = fmpq
                except ImportError:
                    pass
        self.zero, self.one = self.convert(0), self.convert(1)
        self._grid = [self.zero, self.one]

    def scalar(self, a):
        if isinstance(a, (float, complex)):
            raise TypeError("use integers or fractions, never floating point input")
        if isinstance(a, str) or isinstance(a, Fraction):
            r = Fraction(a)
            return self.convert(r.numerator) / self.convert(r.denominator)
        return self.convert(a)

    def point(self, k):
        if not 0 <= k < self.limit:
            raise ValueError("interpolation grid exhausted")
        while len(self._grid) <= k:
            i = len(self._grid)
            self._grid.append(self.convert(digits(i, self.prime) if self.prime else i))
        return self._grid[k]

    def nonzero(self):
        for i in range(1, self.limit):
            yield self.point(i)

    def encode(self, value):
        return [int(i) for i in value.to_list()] if self.prime else str(value)


def transpose(M):
    return [list(row) for row in zip(*M)]


def sub(M, I, J):
    return [[M[i][j] for j in J] for i in I]


def select(x, indices):
    return [x[i] for i in indices]


def dot(a, b):
    return sum((u*v for u, v in zip(a, b) if u != 0 and v != 0), 0)


def mv(M, x):
    return [dot(r, x) for r in M]


def mm(A, B):
    BT = transpose(B)
    return [[dot(r, c) for c in BT] for r in A]


def plus(a, b):
    return [u + v for u, v in zip(a, b)]


def add(A, B):
    return [plus(r, s) for r, s in zip(A, B)]


def subtract(A, B):
    return [[u - v for u, v in zip(r, s)] for r, s in zip(A, B)]


def scale(s, v):
    return [s*u for u in v]


def eye(n, F):
    return [[F.one if i == j else F.zero for j in range(n)] for i in range(n)]


def profile(M):
    """Return original row and column indices of a maximal invertible minor."""
    if not M:
        return [], []
    A = [row.copy() for row in M]
    perm, cols = list(range(len(M))), []
    for j in range(len(A[0])):
        r = len(cols)
        k = next((k for k in range(r, len(A)) if A[k][j] != 0), None)
        if k is None:
            continue
        perm[k], perm[r] = perm[r], perm[k]
        A[k], A[r] = A[r], A[k]
        cols.append(j)
        for l in range(r + 1, len(A)):
            if A[l][j] != 0:
                u = A[l][j] / A[r][j]
                for i in range(j+1, len(A[l])):
                    A[l][i] -= u * A[r][i]
        if len(cols) == len(A):
            break
    return perm[:len(cols)], cols


def inverse(A, F):
    n = len(A)
    M = [r + s for r, s in zip(A, eye(n, F))]
    for j in range(n):
        k = next((k for k in range(j, n) if M[k][j] != 0), None)
        if k is None:
            return None
        M[j], M[k] = M[k], M[j]
        pivot = M[j][j]
        M[j] = [u / pivot for u in M[j]]
        for i in range(n):
            if i != j and M[i][j] != 0:
                t = M[i][j]
                M[i] = [u-t*v for u, v in zip(M[i], M[j])]
    return [r[n:] for r in M]


def rank_factor(A, F):
    I, J = profile(A)
    if len(I) > 2:
        raise ValueError("a variable coefficient has rank greater than two")
    if not I:
        return [[] for _ in A], []
    L = sub(A, range(len(A)), J)
    R = mm(inverse(sub(A, I, J), F), select(A, I))
    return L, R


@dataclass
class Transfer:
    """a D (I-C D)^(-1) b, with D block diagonal in the listed order."""
    C: list
    a: list
    b: list
    dims: tuple
    F: Field

    def __post_init__(self):
        self.m = len(self.dims)
        self.n = len(self.b)
        if any(d not in (1, 2) for d in self.dims):
            raise ValueError("transfer dimensions must be 1 or 2")
        assert sum(self.dims) == self.n == len(self.a) == len(self.C)
        self.blocks = []
        k = 0
        for d in self.dims:
            self.blocks.append(list(range(k, k+d)))
            k += d

    def coords(self, S):
        return [k for i in S for k in self.blocks[i]]

    def zeros(self):
        return [self.F.zero]*self.m

    def embed(self, S, y):
        x = self.zeros()
        for i, t in zip(S, y):
            x[i] = t
        return x

    def restrict(self, S, *, a=None, b=None):
        ix = self.coords(S)
        return Transfer(sub(self.C, ix, ix),
                        select(self.a, ix) if a is None else a,
                        select(self.b, ix) if b is None else b,
                        tuple(self.dims[i] for i in S), self.F)

    def active(self, v):
        return [i for i, B in enumerate(self.blocks) if any(v[k] != 0 for k in B)]

    def edges(self):
        # Directed pairs until skew symmetry has been verified on small supports.
        A = [[sum((self.a[u]*self.C[u][j] for u in B), self.F.zero)
              for j in range(self.n)] for B in self.blocks]
        return {(i, j) for i, r in enumerate(A) for j, B in enumerate(self.blocks)
                if i != j and sum((r[k]*self.b[k] for k in B), self.F.zero) != 0}

    def _system(self, x):
        S = [i for i, z in enumerate(x) if z != 0]
        ix = self.coords(S)
        D = [x[i] for i in S for _ in self.blocks[i]]
        M = [[(self.F.one if i == j else self.F.zero)-self.C[i][j]*z
              for j, z in zip(ix, D)] for i in ix]
        return ix, D, M

    def numerator_nonzero(self, x):
        ix, D, M = self._system(x)
        # The bordered determinant is defined even at a pole.
        B = [r+[self.b[i]] for r, i in zip(M, ix)]
        B.append([-self.a[i]*z for i, z in zip(ix, D)]+[self.F.zero])
        return len(profile(B)[0]) == len(B)

    def shift(self, x):
        """Return (h(x), translated data) or None at a pole."""
        ix, D, M = self._system(x)
        if not ix:
            return self.F.zero, self
        inv = inverse(M, self.F)
        if inv is None:
            return None
        R = [scale(z, r) for z, r in zip(D, inv)]
        C_K = select(self.C, ix)
        L = sub(self.C, range(self.n), ix)
        v = mv(R, select(self.b, ix))
        u = select(self.a, ix)
        Ra = mm(R, C_K)
        return dot(u, v), Transfer(
            add(self.C, mm(L, Ra)), plus(self.a, mv(transpose(Ra), u)),
            plus(self.b, mv(L, v)), self.dims, self.F)


class Solver:
    """A witness is a list of shifts. None means an identically zero transfer."""
    def __init__(self, *, shortcuts=True):
        self.shortcuts = shortcuts
        self.counts = {}

    def count(self, key):
        self.counts[key] = self.counts.get(key, 0) + 1

    @staticmethod
    def _along(T, direction, predicate):
        # The direction proves the new condition at 1. Old conditions hold at 0.
        for c in T.F.nonzero():
            y = scale(c, direction)
            trial = T.shift(y)
            if trial is not None and predicate(*trial):
                return y
        raise AssertionError("line interpolation bound violated")

    def _small(self, T):
        """Test supports of size at most five, expanding only a successful trial."""
        grid = (T.F.point(1), T.F.point(2))
        for k in range(1, min(5, T.m) + 1):
            for S in combinations(range(T.m), k):
                # Zero coordinates outside S contribute identity columns to
                # the bordered determinant. The remaining order is at most 11.
                core = T.restrict(S)
                for values in product(grid, repeat=k):
                    self.count("bordered_minors")
                    if core.numerator_nonzero(values):
                        y = T.embed(S, values)
                        return self._along(T, y, lambda h, _: h != 0)
        return None

    def _grow_edge(self, T, edges):
        # Numerator degree <= 6 in each variable. Including the denominator
        # to exclude poles raises this to at most 8.
        grid = tuple(T.F.point(i) for i in range(1, 9))
        missing = {(i, j) for i in range(T.m) for j in range(T.m)
                   if i != j and (i, j) not in edges}
        for k in (1, 2, 3):
            for S in combinations(range(T.m), k):
                candidates = {(i, j) for i, j in missing if i not in S and j not in S}
                if not candidates:
                    continue
                for values in product(grid, repeat=k):
                    y = T.embed(S, values)
                    self.count("edge_probes")
                    result = T.shift(y)
                    if result is None:
                        continue
                    _, shifted = result
                    new = candidates & shifted.edges()
                    if not new:
                        continue
                    required = edges | {min(new)}
                    step = self._along(T, y, lambda h, W:
                        h != 0 or (len(W.active(W.b)) == T.m
                            and len(W.active(W.a)) == T.m
                            and required <= W.edges()))
                    self.count("graph_grows")
                    return step
        return None

    @staticmethod
    def _quick_zero(T):
        """Optional sufficient tests. The main proof and algorithm do not need these."""
        if not T.m:
            return True
        if any(d != 2 for d in T.dims):
            return False
        # S_i=[b_i,w_i], a_i w_i=1, S_i^{-1}=[p_i ; a_i].
        frames = []
        for I in T.blocks:
            b, a = select(T.b, I), select(T.a, I)
            if dot(a, b) != 0:
                return False
            z, o = T.F.zero, T.F.one
            w = [o/a[0], z] if a[0] != 0 else [z, o/a[1]]
            S = transpose([b, w])
            frames.append((inverse(S, T.F), S))
        blocks = [[mm(mm(frames[i][0], sub(T.C, I, J)), frames[j][1])
                   for j, J in enumerate(T.blocks)] for i, I in enumerate(T.blocks)]
        if all(B[1][0] == 0 for row in blocks for B in row):
            return True
        for j in range(T.m):
            B = blocks[j][j]
            if B[1][0] != 0:
                return False
            d, q = B[1][1]-B[0][0], B[0][1]
            for i in range(T.m):
                blocks[i][j][0][0] += d
                blocks[i][j][0][1] -= q
        for i in range(T.m):
            for j in range(i):
                A, B = blocks[i][j], blocks[j][i]
                if B != [[A[1][1], -A[0][1]], [-A[1][0], A[0][0]]]:
                    return False
        return True

    def all_active(self, original):
        t = original.zeros()
        while True:
            h, T = original.shift(t)
            if h != 0:
                return t
            assert len(T.active(T.a)) == len(T.active(T.b)) == T.m
            if self.shortcuts and self._quick_zero(T):
                self.count("zero_shortcuts")
                return None
            y = self._small(T)
            if y is not None:
                return plus(t, y)
            if T.m <= 5:
                return None
            edges = T.edges()
            if not edges or len(edges) == T.m*(T.m-1):
                return None  # A graph with no edges cannot create any. A clique has none missing.
            step = self._grow_edge(T, edges)
            if step is None:
                return None
            t = plus(t, step)

    def all_inputs(self, original):
        t = original.zeros()
        while True:
            h, T = original.shift(t)
            if h != 0:
                return t
            assert len(T.active(T.b)) == T.m
            L = T.active(T.a)
            if not L:
                return None
            core = T.restrict(L)
            y = self.all_active(core)
            if y is not None:
                return plus(t, T.embed(L, y))
            step = self._new_output(T, L, core)
            if step is None:
                return None
            self.count("output_grows")
            t = plus(t, step)

    def _new_output(self, T, L, core):
        for i, B in enumerate(T.blocks):
            if i in L:
                continue
            for k in B:
                vec = [T.C[r][k] for r in T.coords(L)]
                if all(u == 0 for u in vec):
                    continue
                for c in T.F.nonzero():
                    b = plus(core.b, scale(c, vec))
                    if len(core.active(b)) == core.m:
                        break
                else:
                    raise AssertionError("all choices made some input vanish")
                y = self.all_active(T.restrict(L, b=b))
                if y is not None:
                    return self._along(T, T.embed(L, y), lambda h, W:
                        h != 0 or (len(W.active(W.b)) == T.m
                            and set(L+[i]) <= set(W.active(W.a))))
        return None

    def solve(self, original):
        """Find a regular point of nonzero transfer, or prove that none exists."""
        t = original.zeros()
        while True:
            h, T = original.shift(t)
            if h != 0:
                return t
            R = T.active(T.b)
            if not R or not T.active(T.a):
                return None
            y = self.all_inputs(T.restrict(R))
            if y is not None:
                return plus(t, T.embed(R, y))
            step = self._new_input(T, R)
            if step is None:
                return None
            self.count("input_grows")
            t = plus(t, step)

    def _new_input(self, T, R):
        for i, B in enumerate(T.blocks):
            if i in R:
                continue
            for k in B:
                a = select(T.C[k], T.coords(R))
                if all(u == 0 for u in a):
                    continue
                y = self.all_inputs(T.restrict(R, a=a))
                if y is not None:
                    return self._along(T, T.embed(R, y), lambda h, W:
                        h != 0 or set(R+[i]) <= set(W.active(W.b)))
        return None


def evaluate(A0, terms, x):
    M = [r.copy() for r in A0]
    for A, t in zip(terms, x):
        if t != 0:
            M = add(M, [scale(t, r) for r in A])
    return M


def residual(M, I, J, U, V, F):
    """Schur complement of a fixed numeric pivot, in transfer form."""
    n, d = len(M), len(V)
    if not I:
        return [[F.zero]*d for _ in range(d)], U, V
    P = inverse(sub(M, I, J), F)
    VJ = sub(V, range(d), J)
    W = mm(P, select(U, I))
    C = [scale(-F.one, r) for r in mm(VJ, W)]
    L = subtract(U, mm(sub(M, range(n), J), W))
    R = subtract(V, mm(mm(VJ, P), select(M, I)))
    return C, L, R


def symbolic_rank(A0, terms, *, prime=0, fast=True, shortcuts=True):
    """Return JSON-compatible rank, row/column pivot sets and a verified assignment.

    Entries are integers or strings such as '3/7'. If prime is provided, finite
    field entries of the witness are coefficient lists in the specified basis.
    Indices start at zero. Input is rectangular with at least one row and column.
    """
    if not A0 or not A0[0]:
        raise ValueError("supply at least one row and one column")
    n, p = len(A0), len(A0[0])
    if any(len(A) != n or any(len(r) != p for r in A) for A in [A0]+list(terms)):
        raise ValueError("all matrices must have the shape of the constant matrix")
    F = Field(len(terms), prime, fast=fast)
    def convert(A):
        return [[F.scalar(x) for x in row] for row in A]
    A0 = convert(A0)
    converted = [convert(A) for A in terms]
    ids, dims, U, V = [], [], [[] for _ in A0], []
    for k, A in enumerate(converted):
        L, R = rank_factor(A, F)
        if R:
            ids.append(k)
            dims.append(len(R))
            U = [row+tail for row, tail in zip(U, L)]
            V.extend(R)
    solver = Solver(shortcuts=shortcuts)
    point = [F.zero] * len(terms)
    history = []
    while True:
        M = evaluate(A0, converted, point)
        I, J = profile(M)
        assert not history or len(I) > history[-1]
        history.append(len(I))
        if len(I) == min(n, p) or not V:
            break
        C, L, R = residual(M, I, J, U, V, F)
        step = None
        for i in range(n):
            if i in I or all(u == 0 for u in L[i]):
                continue
            for j in range(p):
                if j in J:
                    continue
                T = Transfer(C, L[i], [row[j] for row in R], tuple(dims), F)
                step = solver.solve(T)
                if step is not None:
                    assert T.shift(step)[0] != 0
                    break
            if step is not None:
                break
        if step is None:
            break
        for k, t in zip(ids, step):
            point[k] += t

    # Preserve a nonzero minor while putting every coordinate in a 3-point grid.
    for k in ids:
        for c in (F.zero, F.one, F.point(2)):
            point[k] = c
            if len(profile(sub(evaluate(A0, converted, point), I, J))[0]) == len(I):
                break
        else:
            raise AssertionError("degree-two specialization failed")
    final = evaluate(A0, converted, point)
    assert len(profile(final)[0]) == len(I) == len(profile(sub(final, I, J))[0])
    out = dict(rank=len(I), rows=I, columns=J, assignment=[F.encode(z) for z in point],
               rank_history=history, counts=solver.counts, characteristic=prime)
    if prime:
        out.update(modulus_coefficients=F.modulus)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("json_path", nargs="?", help="input file, defaults to stdin")
    parser.add_argument("--stdlib", action="store_true", help="use fractions.Fraction over Q")
    parser.add_argument("--no-shortcuts", action="store_true", help="disable optional zero tests")
    args = parser.parse_args()
    if args.json_path:
        with open(args.json_path, encoding="utf-8") as f:
            data = json.load(f)
    else:
        data = json.load(sys.stdin)
    print(json.dumps(symbolic_rank(**data, fast=not args.stdlib,
                                   shortcuts=not args.no_shortcuts), indent=2))


if __name__ == "__main__":
    main()
