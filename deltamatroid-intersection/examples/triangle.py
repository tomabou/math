#!/usr/bin/env python3
"""Reproduce the triangle, its cancellation and all 343 labelings.

Only the final cross-check imports the recursive solver. The rest computes
the actual six-by-six determinants by Laplace expansion over F_7[z].
Vertices in printed traces use the paper's one-based numbering.
"""
from collections import Counter
from functools import cache
from itertools import product
from math import inf
from pathlib import Path
import sys

P = 7
WEIGHTS = (3, 2, 2)
A = ((0, 1, 1), (-1, 0, 1), (-1, -1, 0))
FREE = "***"
ZERO = ()
ONE = (1,)


def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return tuple(poly)


def add(f, g, sign=1):
    row = list(f) + [0] * max(0, len(g) - len(f))
    for i, a in enumerate(g):
        row[i] = (row[i] + sign * a) % P
    return trim(row)


def mul(f, g):
    if not f or not g:
        return ZERO
    row = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                row[i + j] = (row[i + j] + a * b) % P
    return trim(row)


def monomial(scalar, degree):
    return (0,) * degree + (scalar % P,) if scalar % P else ZERO


def order(f):
    return next((i for i, a in enumerate(f) if a), inf)


def determinant(matrix):
    """One subproblem per set of remaining columns. Signs use local positions."""
    n = len(matrix)

    @cache
    def expand(columns):
        if not columns:
            return ONE
        row = matrix[n - len(columns)]
        total = ZERO
        for position, col in enumerate(columns):
            if row[col]:
                minor = expand(columns[:position] + columns[position + 1:])
                total = add(total, mul(row[col], minor), (-1) ** position)
        return total

    return expand(tuple(range(n)))


def state_det(labels, state):
    # Side-major order. Each decision selects the two rows e and e+3.
    rows = []
    for side in (0, 1):
        for e, decision in enumerate(state):
            row = [ZERO] * 6
            if decision != "-":  # in or free
                for j, value in enumerate(A[e]):
                    row[3 * side + j] = monomial(value, 0)
            if decision != "+":  # out or free
                row[3 * (1 - side) + e] = monomial((-1) ** side * labels[e], WEIGHTS[e])
            rows.append(row)
    return determinant(rows)


def triangle_formula(labels):
    d1, d2, d3 = (monomial(x, w) for x, w in zip(labels, WEIGHTS))
    pf = mul(mul(d1, d2), d3)
    for d in (d1, d2, d3):
        pf = add(pf, d, -1)
    return mul(pf, pf)


def endpoints(state, e):
    return tuple(state[:e] + sign + state[e + 1:] for sign in "+-")


def greedy(table, trace=False):
    if not table[FREE]:
        return None
    state = FREE
    for e in range(3):
        yes, no = endpoints(state, e)
        a, b = order(table[yes]), order(table[no])
        state = yes if a <= b else no
        if trace:
            print(f"  vertex {e + 1}: in {a}, out {b} -> {state}")
    return tuple(i for i, sign in enumerate(state) if sign == "+")


def check_case(labels, trace=False):
    table = {"".join(s): state_det(labels, s) for s in product("+-*", repeat=3)}
    assert table[FREE] == triangle_formula(labels)
    assert (order(table[FREE]) == 4) == ((labels[1] + labels[2]) % P != 0)
    for state, free in table.items():
        # Check the mixed term and both orders for every available decision.
        for e, sign in enumerate(state):
            if sign != "*":
                continue
            a, d = (table[endpoint] for endpoint in endpoints(state, e))
            mixed = add(add(free, a, -1), d, -1)
            assert mul(mixed, mixed) == mul((4,), mul(a, d))
            assert min(order(a), order(d)) <= order(free)
    if trace:
        print(f"labels {labels}, root order {order(table[FREE])}")
    choice = greedy(table, trace)
    if choice is None:
        assert order(table[FREE]) == inf
        return choice, "zero"
    weight = sum(WEIGHTS[i] for i in choice)
    assert choice in ((), (0, 1), (0, 2), (1, 2))
    assert 2 * (sum(WEIGHTS) - weight) <= order(table[FREE])
    if trace:
        print(f"  answer {tuple(i + 1 for i in choice)}, weight {weight}")
    return choice, "optimal" if weight == 5 else "suboptimal"


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions by omitting -O.")
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "reference" / "solver"))
    from delta_intersection import maximum_common_set
    from fields import Field

    assert check_case((1, 1, 1), trace=True)[0] == (0, 1)
    assert check_case((1, 1, -1), trace=True)[0] == (1, 2)
    field = Field(P)
    counts = Counter()
    for labels in product(range(P), repeat=3):
        answer, outcome = check_case(labels)
        recovered = maximum_common_set(A, A, p=P, specialization=(field, labels),
                                       weights=WEIGHTS, check=True)
        assert recovered == answer, (labels, answer, recovered)
        counts[outcome] += 1
    assert counts == {"optimal": 294, "suboptimal": 42, "zero": 7}
    print("343 labelings, 9261 partial states and 343 recursive answers checked.")
    print("294 optimal, 42 feasible but suboptimal, 7 zero determinants.")


if __name__ == "__main__":
    main()
