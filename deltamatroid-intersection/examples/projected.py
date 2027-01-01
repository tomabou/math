#!/usr/bin/env python3
"""Small projected examples, including a weighted linear matroid parity instance.

Local input indices are public first, then private. Every printed and returned
index is zero-based. These demonstrations use the prime-field Python solver.
"""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "reference" / "solver"))
from handoff_check import det
from weighted import maximum_weight_common_set


def reduce_projected(n, a, b, s, t, p):
    """Embed two sides into the order public, left private, right private, h."""
    x, y = len(a) - n, len(b) - n
    assert n >= 0 and x >= 0 and y >= 0
    public = list(range(n))
    left = list(range(n, n + x))
    right = list(range(n + x, n + x + y))
    h = n + x + y

    def extend(matrix, twist, own, other):
        assert all(len(row) == len(matrix) for row in matrix)
        mapped = public + own
        assert set(twist) <= set(range(len(mapped)))
        assert len(set(twist)) == len(twist)
        wide = [[0] * (h + 1) for _ in range(h + 1)]
        for i, row in zip(mapped, matrix):
            for j, value in zip(mapped, row):
                wide[i][j] = value % p
        for i in other + [h]:
            for j in other + [h]:
                wide[i][j] = int(i == j) if p == 2 else ((j > i) - (j < i)) % p
        bits = {mapped[i] for i in twist}
        if len(twist) % 2:
            bits.add(h)
        return wide, bits

    A, S = extend(a, s, left, right)
    B, T = extend(b, t, right, left)
    return A, B, S, T


def solve_projected(a, b, weights, s=(), t=(), *, p=3, seed=None):
    n = len(weights)
    A, B, S, T = reduce_projected(n, a, b, s, t, p)
    padded = list(weights) + [0] * (len(A) - n)
    answer = maximum_weight_common_set(A, B, padded, S, T, p=p, seed=seed,
                                       error_bits=12, check=True)
    if answer is None:
        return None
    public = tuple(i for i in answer if i < n)
    left = tuple(i - n for i in answer if n <= i < len(a))
    right = tuple(i - len(a) for i in answer if len(a) <= i < len(A) - 1)
    return public, left, right


def independent_pairs(columns, profits, *, p, seed):
    """Give the column-side test a private coordinate for each matrix row."""
    n, r = len(columns), len(columns[0])
    assert n == 2 * len(profits) and all(len(col) == r for col in columns)
    a = [[0] * (n + r) for _ in range(n + r)]
    b = [[0] * n for _ in range(n)]
    for i, col in enumerate(columns):
        for j, value in enumerate(col):
            a[i][n + j], a[n + j][i] = value, -value
    for i in range(0, n, 2):
        b[i][i + 1], b[i + 1][i] = 1, -1
    weights = [x for profit in profits for x in (profit, 0)]
    return solve_projected(a, b, weights, p=p, seed=seed)


def feasible_sets(a, twist, p):
    result = set()
    for choice in product((0, 1), repeat=len(a)):
        ids = [i for i, bit in enumerate(choice) if bool(bit) != (i in twist)]
        if det([[a[i][j] % p for j in ids] for i in ids], p):
            result.add(choice)
    return result


def check_small(p):
    """All two-by-two skew matrices and twists, with one private bit per side."""
    diagonals = list(product(range(p), repeat=2)) if p == 2 else [(0, 0)]
    twists = [set(), {0}, {1}, {0, 1}]
    sides = []
    for (a, d), b, s in product(diagonals, range(p), twists):
        mat = [[a, b], [(-b) % p, d]]
        sides.append((mat, s, feasible_sets(mat, s, p)))
    for (a, s, fa), (b, t, fb) in product(sides, repeat=2):
        A, B, S, T = reduce_projected(1, a, b, s, t, p)
        common = feasible_sets(A, S, p) & feasible_sets(B, T, p)
        triples = {(z, u, v) for z, u, v in product((0, 1), repeat=3)
                   if (z, u) in fa and (z, v) in fb}
        assert {w[:3] for w in common} == triples
        for z, u, v in triples:
            assert (z, u, v, (z + u + v) % 2) in common
    return len(sides) ** 2


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions by omitting -O.")
    j = [[0, 1], [-1, 0]]
    both = solve_projected(j, j, [1], seed=7)
    assert both == ((0,), (0,), (0,))
    print(f"Shared public vertex and two private partners: {both}")
    assert solve_projected([[0]], [[0]], [1], s=(0,), seed=7) is None
    assert solve_projected([], [], [], seed=7) == ((), (), ())
    e1, e2, e3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    cols = (e1, e2, e3, e1, e2, e2)
    profits = (5, 8, 13)
    chosen = independent_pairs(cols, profits, p=3, seed=17)
    assert chosen == ((2, 3), (0, 2), ())
    print(f"Parity columns and private witnesses: {chosen}, profit 8")
    for prime in (2, 3):
        print(f"F_{prime}: {check_small(prime)} pairs of two-by-two presentations checked.")


if __name__ == "__main__":
    main()
