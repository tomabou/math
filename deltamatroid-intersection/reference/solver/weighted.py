"""Signed maximum-weight linear delta-matroid intersection. Python 3.10+.

Indices start at 0. A feasible empty set is (), and failure is None.
This file reuses the nonnegative-weight recovery from delta_intersection.py.
"""

from itertools import product
from operator import index
from random import Random, SystemRandom

from delta_intersection import maximum_common_set, recover_in_field
from fields import Field


def _prepare(a, b, weights, twist_a, twist_b):
    n = len(a)
    w = tuple(map(index, weights))
    if len(b) != n or len(w) != n:
        raise ValueError("expected two matrices and one integer weight per element")
    negative = {i for i, v in enumerate(w) if v < 0}
    left = set(map(index, twist_a)) ^ negative
    right = set(map(index, twist_b)) ^ negative
    return w, negative, left, right, tuple(map(abs, w))


def _restore(y, negative):
    return None if y is None else tuple(sorted(negative.symmetric_difference(y)))


def recover_signed_in_field(a, b, weights, twist_a=(), twist_b=(), *,
                            field, labels, check=False, backend="fast", square_mm=None):
    """One fixed-label trial. Entries and labels already belong to field.

    Use canonical field elements, with Python integers 0 and 1 for zero and one.
    A returned tuple is always feasible. Arbitrary fixed labels can miss the
    optimum, even when the instance is feasible.
    """
    _, negative, left, right, u = _prepare(a, b, weights, twist_a, twist_b)
    y = recover_in_field(a, b, left, right, field=field, labels=labels,
                         weights=u, check=check, backend=backend, square_mm=square_mm)
    return _restore(y, negative)


def _working_field(p, target):
    """First verified extension of the least degree with p**degree >= target."""
    k = Field(p)
    if p >= target:
        return k
    degree = 2
    while p**degree < target:
        degree += 1
    # Each candidate is monic with a nonzero constant term. The Field
    # constructor checks for irreducibility over the input prime field.
    for h in product(range(p), repeat=degree):
        if not h[0]:
            continue
        try:
            return Field(p, h + (1,))
        except ValueError:
            continue
    raise ArithmeticError("no irreducible polynomial found")


def maximum_weight_common_set(a, b, weights, twist_a=(), twist_b=(), *,
                              p=1_000_000_007, error_bits=None, seed=None,
                              check=False, backend="fast"):
    """Return a maximum-weight common set with high probability over GF(p).

    The two matrices have integer entries reduced modulo the prime p < 2**64.
    Independent uniform sampling gives error <= 2**(-error_bits). When omitted,
    error_bits = ceil(log2(n+1)) for n > 0. A fixed seed is for reproducible
    tests only. A tuple is feasible even on an unlucky run. Large absolute
    integer weights consume space and time proportional to polynomial degrees.
    """
    w, negative, left, right, u = _prepare(a, b, weights, twist_a, twist_b)
    n = len(w)
    repeats = max(1, n.bit_length()) if error_bits is None else index(error_bits)
    if repeats < 1:
        raise ValueError("error_bits must be positive")
    p = index(p)
    # A power-of-two subset gives independent samples with a fixed bit budget.
    bits = max(1, (2*n-1).bit_length())
    field = _working_field(p, 1 << bits)
    rng = SystemRandom() if seed is None else Random(seed)
    best, score = None, None
    for _ in range(repeats):
        labels = [rng.getrandbits(bits) for _ in w]
        y = maximum_common_set(a, b, left, right, p=p, weights=u,
                               specialization=(field, labels),
                               check=check, backend=backend)
        x = _restore(y, negative)
        if x is not None:
            val = sum(w[i] for i in x)
            if score is None or val > score:
                best, score = x, val
            if val == sum(t for t in w if t > 0):
                break  # Even dropping the feasibility constraints cannot help.
    return best


if __name__ == "__main__":
    j = [[0, 1], [-1, 0]]
    for w in [(5, -2), (1, -3), (0, 0)]:
        x = maximum_weight_common_set(j, j, w, p=3, seed=17, error_bits=12)
        print("weights", w, "set", x, "sum", None if x is None else sum(w[i] for i in x))
