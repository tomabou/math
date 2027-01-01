"""Right kernels over K(z) with polynomial columns and a degree-sum bound.

Polynomials are tuples of coefficients in ascending order, () represents zero.
A matrix is a list of lists of polynomials. This small-input implementation uses
classical dense products and elimination. See the proof for fast replacements.
"""
from __future__ import annotations

from math import inf

ZERO = ()
ONE = (1,)
Z = (0, 1)


class RowDependency(Exception):
    """The input rows are dependent over the rational function field."""


def poly(v):
    v = list(v)
    while v and v[-1] == 0:
        v.pop()
    return tuple(v)


def constant(a):
    return (a,) if a else ZERO


def valuation(f):
    return next((i for i, c in enumerate(f) if c), inf)


def cols(a, jj):
    return [[row[j] for j in jj] for row in a]


def zeros(m, n):
    return [[ZERO] * n for _ in range(m)]


def shift_bounds(a, s):
    """Bounds on the columns after a product with a matrix of column degrees s."""
    return [max(s[i] + len(f)-1 for i, f in enumerate(col) if f) for col in zip(*a)]


def respects(a, s):
    return all(len(row[j]) <= s[j]+1 for row in a for j in range(len(s)))


class PolynomialMatrices:
    def __init__(self, field, check=False):
        self.k = field
        self.check = check

    def add(self, f, g):
        if not f:
            return g
        if not g:
            return f
        if len(f) < len(g):
            f, g = g, f
        v = list(f)
        for i, b in enumerate(g):
            if b:
                v[i] = self.k.add(v[i], b)
        return poly(v)

    def neg(self, f):
        return tuple(map(self.k.neg, f))

    def mul(self, f, g):
        if not f or not g:
            return ZERO
        if f == ONE:
            return g
        if g == ONE:
            return f
        if f == Z:
            return (0,) + g
        if g == Z:
            return (0,) + f
        add, mul = self.k.add, self.k.mul
        v = [0] * (len(f)+len(g)-1)
        for i, a in enumerate(f):
            if a:
                for j, b in enumerate(g):
                    if b:
                        v[i+j] = add(v[i+j], mul(a, b))
        return poly(v)

    def det2(self, a):
        (x, y), (w, t) = a
        return self.add(self.mul(x, t), self.neg(self.mul(y, w)))

    def plus(self, a, b):
        return [[self.add(f, g) for f, g in zip(row, other)]
                for row, other in zip(a, b)]

    def mm(self, a, b):
        """Small-input product. Replace by fast polynomial MM in the time bound."""
        assert len(a[0]) == len(b)
        c = zeros(len(a), len(b[0]))
        for i, row in enumerate(a):
            for t, f in enumerate(row):
                if f:
                    for j, g in enumerate(b[t]):
                        if g:
                            c[i][j] = self.add(c[i][j], self.mul(f, g))
        return c

    def _step(self, a, s):
        """One order of cancellation. Pivot in nondecreasing shift order."""
        k = self.k
        m, n = len(a), len(s)
        row = [[f[0] if f else 0 for f in line] for line in a]
        pivots = []
        for j in sorted(range(n), key=s.__getitem__):
            t = len(pivots)
            if t == m:
                break
            p = next((i for i in range(t, m) if row[i][j]), None)
            if p is None:
                continue
            row[p], row[t] = row[t], row[p]
            inv = k.inv(row[t][j])
            row[t] = [k.mul(x, inv) for x in row[t]]
            for i in range(m):
                if i != t and row[i][j]:
                    u = k.neg(row[i][j])
                    row[i] = [k.add(x, k.mul(u, y)) for x, y in zip(row[i], row[t])]
            pivots.append(j)
        pivot_set = set(pivots)
        p = zeros(n, n)
        d = list(s)
        for j in range(n):
            if j in pivot_set:
                p[j][j] = Z
                d[j] += 1
            else:
                p[j][j] = ONE
                for t, i in enumerate(pivots):
                    if row[t][j]:
                        assert s[i] <= s[j]
                        p[i][j] = constant(k.neg(row[t][j]))
        return p, d, pivot_set

    def _order(self, a, s, h):
        """P nonsingular, a P = 0 mod z^h, total shifted degree <= |s|+rows*h."""
        if h == 1:
            p, d, _ = self._step(a, s)
            return p, d
        h1 = h//2
        first = [[poly(f[:h1]) for f in row] for row in a]
        p, b = self._order(first, s, h1)
        ap = self.mm(a, p)
        if self.check:
            assert all(not any(f[:h1]) for row in ap for f in row)
        rem = [[poly(f[h1:h]) for f in row] for row in ap]
        q, d = self._order(rem, b, h-h1)
        return self.mm(p, q), d

    def kernel(self, a, s):
        """Return a polynomial right basis and shifted bounds, or raise RowDependency.

        a has r rows and n columns, with 1 <= r <= n. The returned P has n rows
        and n-r independent columns. For any other matrix C with the same degree
        bounds s, C P satisfies the returned degree bounds and their sum <= sum(s).
        """
        r, n = len(a), len(s)
        assert 1 <= r <= n
        if self.check:
            assert all(len(row) == n for row in a)
            assert respects(a, s)
        if all(len(f) <= 1 for row in a for f in row):
            step, _, piv = self._step(a, s)
            if len(piv) < r:
                raise RowDependency
            keep = [j for j in range(n) if j not in piv]
            ans, bounds = cols(step, keep), [s[j] for j in keep]
        else:
            budget = sum(s)
            h = max(1, (2*budget + r-1)//r)
            trunc = [[poly(f[:h]) for f in row] for row in a]
            p, d = self._order(trunc, s, h)
            assert sum(d) <= budget + r*h
            small = [j for j in range(n) if d[j] < h]
            large = [j for j in range(n) if d[j] >= h]
            if len(large) < r:
                raise RowDependency
            assert 2*len(large) <= 3*r
            lo, hi = cols(p, small), cols(p, large)
            prod = self.mm(a, hi)
            if self.check:
                assert all(not any(f[:h]) for row in prod for f in row)
            g = [[f[h:] for f in row] for row in prod]
            t = [d[j]-h for j in large]
            if r == 1:
                if not g[0][0]:
                    raise RowDependency
                ans, bounds = lo, [d[j] for j in small]
            else:
                mid = r//2
                u, bu = self.kernel(g[:mid], t)
                v, bv = self.kernel(self.mm(g[mid:], u), bu)
                high_answer = self.mm(hi, self.mm(u, v))
                ans = [x+y for x, y in zip(lo, high_answer)]
                bounds = [d[j] for j in small] + [h+c for c in bv]
        if self.check:
            assert len(bounds) == n-r and sum(bounds) <= sum(s)
            assert all(x <= y for x, y in zip(shift_bounds(ans, s), bounds))
            assert all(not f for row in self.mm(a, ans) for f in row)
        return ans, bounds
