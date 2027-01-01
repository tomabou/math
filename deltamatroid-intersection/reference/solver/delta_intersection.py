"""Exact-arithmetic reference algorithm for maximum linear delta-matroid intersection.

The fast backend uses polynomial degree grouping, an exact convolution
over an auxiliary algebra, and a recursive column rank profile. By default the
square product uses Strassen. It is replaceable using the square_mm argument.
"""
from __future__ import annotations

from math import inf
from operator import index
from random import Random, SystemRandom

from fields import Field, FieldSetupFailure
from fast_poly import FastPolynomialMatrices
from poly_kernel import (PolynomialMatrices, RowDependency, constant,
                         respects, valuation, zeros)


def _check_matrix(a, p):
    n = len(a)
    if any(len(row) != n for row in a):
        raise ValueError("input matrices must be square")
    for i in range(n):
        for j in range(i+1):
            if (index(a[i][j]) + index(a[j][i])) % p:
                raise ValueError("expected skew symmetry over the indicated field")


def contract_twist(a, twist, p):
    """Move each twisted label to a terminal and add a new leaf with that label."""
    if p < 2:
        raise ValueError("expected a positive prime")
    _check_matrix(a, p)
    return _attach_leaves([[index(x) % p for x in row] for row in a], twist, p-1)


def _attach_leaves(a, twist, minus_one):
    t = sorted({index(i) for i in twist})
    n = len(a)
    if any(i < 0 or i >= n for i in t):
        raise ValueError("invalid twist")
    b = [[0]*(n+len(t)) for _ in range(n+len(t))]
    dest = list(range(n))
    for j, i in enumerate(t, start=n):
        dest[i] = j
        b[i][j], b[j][i] = 1, minus_one
    for i in range(n):
        for j in range(n):
            b[dest[i]][dest[j]] = a[i][j]
    return b


def _candidates(n, a, b, k, labels, weights):
    """Rows in interleaved order, then all terminals. Return IN, OUT, fixed."""
    m = len(a)+len(b)
    raw = zeros(m, m)
    for side, c, offset in ((0, a, 2*n), (1, b, n+len(a))):
        ii = [2*i+side for i in range(n)] + list(range(offset, offset+len(c)-n))
        for i, row in zip(ii, c):
            for j, val in zip(ii, row):
                raw[i][j] = constant(val)
    out = zeros(2*n, m)
    for i, (x, w) in enumerate(zip(labels, weights)):
        if x:
            out[2*i][2*i+1] = (0,)*w+(x,)
            out[2*i+1][2*i] = (0,)*w+(k.neg(x),)
    return raw[:2*n], out, raw[2*n:]


def _recover(ring, a, b, s, first, trace):
    """a and b each have size 2m x 2m. All decisions here are binary."""
    size = len(s)
    if ring.check:
        assert len(a) == len(b) == size and size % 2 == 0
        assert respects(a, s) and respects(b, s)
    if size == 2:
        u = valuation(ring.det2(a))
        v = valuation(ring.det2(b))
        if min(u, v) == inf:
            raise AssertionError("no valid leaf at a nonsingular node")
        if trace is not None:
            trace.append((first, u, v))
        return [u <= v]       # deterministic tie break: keep the element

    cut = 2*(size//4)
    # Left child. The right rows are still undecided.
    right = ring.plus(a[cut:], b[cut:])
    kr, sl = ring.kernel(right, s)
    left_ans = _recover(ring, ring.mm(a[:cut], kr), ring.mm(b[:cut], kr),
                        sl, first, trace)
    # Right child. Rebuild the left rows in the PARENT coordinates.
    left = [(a if left_ans[i//2] else b)[i] for i in range(cut)]
    kl, sr = ring.kernel(left, s)
    right_ans = _recover(ring, ring.mm(a[cut:], kl), ring.mm(b[cut:], kl),
                         sr, first+cut//2, trace)
    return left_ans + right_ans


def solve_contracted(n, a, b, *, p=1_000_000_007, seed=None, error_bits=32,
                     weights=None, check=False, trace=None, specialization=None,
                     backend="fast", square_mm=None):
    """Ground elements are 0..n-1. Further indices in a and b are fixed terminals.

    Input entries are ordinary integers interpreted in GF(p). Returns an increasing
    tuple of selected elements, including () for the empty set, or None when the
    specialized polynomial vanishes or finite-field setup fails. The probability of
    missing an optimum is at most 2**(-error_bits) for independent uniform draws.
    For reproducible tests a seed may be passed. Supplying specialization=(field,
    labels) overrides the random choice and removes the probability guarantee.
    Weights, if supplied, must be nonnegative integers. Large weights cost space.
    The default backend="fast" accepts an optional function square_mm(a,b) for
    square field products (same power-of-two size, two lists of lists, read-only
    inputs). It must use the arithmetic of the WORKING field. For an extension,
    pass specialization when providing a callback, or use the default Strassen.
    backend="reference" uses elementary arithmetic for checking small cases.
    """
    if n < 0 or min(len(a), len(b)) < n or error_bits < 0:
        raise ValueError("invalid dimension or error budget")
    if weights is None:
        weights = [1]*n
    if len(weights) != n or any(not isinstance(w, int) or w < 0 for w in weights):
        raise ValueError("expected one nonnegative integer weight per element")
    if specialization is None:
        rng = SystemRandom() if seed is None else Random(seed)
        # Factor 2 also covers characteristic 2 with arbitrary diagonal.
        try:
            k = Field.large_enough(p, max(2, (2*n) << (error_bits+1)), rng,
                                   failure_bits=error_bits+1)
        except FieldSetupFailure:
            return None
        labels = [rng.randrange(k.q) for _ in range(n)]
    else:
        k, labels = specialization
        if k.p != p or len(labels) != n or any(not 0 <= x < k.q for x in labels):
            raise ValueError("invalid specialization")
    _check_matrix(a, p)
    _check_matrix(b, p)
    if square_mm is not None and specialization is None and k.d > 1:
        raise ValueError("supply the extension field and labels for custom MM")
    norm = lambda c: [[index(x) % p for x in row] for row in c]
    return _solve_evaluated(n, norm(a), norm(b), k, labels, weights, check, trace,
                            backend, square_mm)


def _solve_evaluated(n, a, b, k, labels, weights, check, trace, backend, square_mm):
    if backend == "fast":
        ring = FastPolynomialMatrices(k, check, square_mm=square_mm)
    elif backend == "reference" and square_mm is None:
        ring = PolynomialMatrices(k, check)
    else:
        raise ValueError("choose backend='fast' or backend='reference'")
    ia, ob, fixed = _candidates(n, a, b, k, labels, weights)
    shift = [max(1, w) for w in weights for _ in range(2)] + [1]*len(fixed)
    try:
        if fixed:
            ker, shift = ring.kernel(fixed, shift)
            if n == 0:
                return ()
            ia = ring.mm(ia, ker)
            ob = ring.mm(ob, ker)
        if n == 0:
            return ()
        ring.kernel(ring.plus(ia, ob), shift)  # exact nonsingularity test in K(z)
    except RowDependency:
        return None
    yes = _recover(ring, ia, ob, shift, 0, trace)
    return tuple(i for i in range(n) if yes[i])


def maximum_common_set(a, b, twist_a=(), twist_b=(), *, p=1_000_000_007, **kwargs):
    """Solve for D(a) * twist_a and D(b) * twist_b over GF(p)."""
    if len(a) != len(b):
        raise ValueError("the ground sets differ in size")
    aa = contract_twist(a, twist_a, p)
    bb = contract_twist(b, twist_b, p)
    return solve_contracted(len(a), aa, bb, p=p, **kwargs)


def recover_in_field(a, b, twist_a=(), twist_b=(), *, field, labels,
                     weights=None, check=False, trace=None, backend="fast",
                     square_mm=None):
    """Recover from a specified specialization over any exact working field.

    Coefficients and labels must be in the given field, with canonical zero and
    one compatible with Python 0 and 1. field supplies add, neg, mul, inv, and
    p (characteristic, 0 for rationals). The caller chooses the labels. For
    independent uniform samples from Q distinct values the bound in the paper
    holds. No reduction modulo a prime is performed on this path.
    """
    n = len(a)
    if len(b) != n or len(labels) != n:
        raise ValueError("incompatible dimensions")
    for matrix in (a,b):
        if any(len(row) != n for row in matrix):
            raise ValueError("expected a square matrix")
        for i in range(n):
            for j in range(i+1):
                if field.add(matrix[i][j], matrix[j][i]):
                    raise ValueError("expected skew symmetry in the given field")
    if weights is None:
        weights = [1]*n
    if len(weights) != n or any(not isinstance(w, int) or w < 0 for w in weights):
        raise ValueError("expected one nonnegative integer weight per element")
    aa = _attach_leaves(a, twist_a, field.neg(1))
    bb = _attach_leaves(b, twist_b, field.neg(1))
    return _solve_evaluated(n,aa,bb,field,labels,weights,check,trace,backend,square_mm)


if __name__ == "__main__":
    # Feasible sets for a: {}, {0,1}, {1,2}, {2,3}, {0,1,2,3}.
    # Feasible sets for b: {}, {0,1}, {1,2}.
    a = [[0,1,0,0], [-1,0,1,0], [0,-1,0,1], [0,0,-1,0]]
    b = [[0,1,0,0], [-1,0,1,0], [0,-1,0,0], [0,0,0,0]]
    trace = []
    print("maximum common set:", maximum_common_set(a,b,seed=13,check=True,trace=trace))
    print("(element, order if in, order if out):", trace)
