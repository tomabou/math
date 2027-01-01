"""Verify Figure 1 and the solver's coordinate order using only chain7.json.

Run with Python 3.10 or later and SymPy. This script never imports rank2.
"""
import json
from pathlib import Path
import sys

import sympy as sp


def double_diagonal(values):
    """Return the matrix whose i-th diagonal block is values[i] I_2."""
    return sp.diag(*(x for x in values for _ in range(2)))


def translate(C, a, b, z):
    """Calculate the translated rows, columns and all ordered interactions."""
    Z = double_diagonal(z)
    assert (C * Z)**3 == sp.zeros(14)
    T = (sp.eye(14) - C * Z).inv()
    b1 = T * b
    a1 = a * (sp.eye(14) - Z * C).inv()
    C1 = T * C
    H = sp.zeros(7)
    for i in range(7):
        for j in range(7):
            I = slice(2 * i, 2 * i + 2)
            J = slice(2 * j, 2 * j + 2)
            H[i, j] = (a1[:, I] * C1[I, J] * b1[J, :])[0].expand()
    return a1, b1, H


def check(filename):
    data = json.loads(Path(filename).read_text(encoding="utf-8"))
    xs = sp.symbols("x1:8")
    M0 = sp.Matrix(data["A0"])
    terms = list(map(sp.Matrix, data["terms"]))
    assert len(terms) == 7 and all(M.rank() == 2 for M in terms)
    assert M0.shape == (15, 15) and M0.rank() == 14
    D = -sum(terms, sp.zeros(15))
    a, b, C = D[-1, :14], M0[:14, -1], D[:14, :14]
    X = double_diagonal(xs)
    M = M0 + sum((x * T for x, T in zip(xs, terms)), sp.zeros(15))
    expected = (sp.eye(14) - C * X).row_join(b).col_join((-a * X).row_join(sp.zeros(1)))
    assert M == expected
    order = [0] + list(range(3, 14, 2)) + list(range(12, 1, -2)) + [1]
    assert sorted(order) == list(range(14))
    assert (C * X).extract(order, order).is_lower
    assert C.diagonal() == sp.zeros(1, 14)
    assert (sp.eye(14) - C * X).det() == 1
    assert sp.expand(M.det(method="domain-ge") + sp.prod(xs)**2) == 0
    print("det(I-CX) = 1, det(B) = -(x1...x7)^2")

    # Both paths are checked symbolically before any point evaluations.
    u, v = sp.symbols("u v")
    for figure in (True, False):
        z = [0, u, v, 0, 0, 0, 0] if figure else [u, v, 0, 0, 0, 0, 0]
        a1, b1, H = translate(C, a, b, z)
        E = sp.zeros(7)
        if figure:
            assert b1 == sp.Matrix([1, u * (1 + v), 1 + v, 0] + [1, 0] * 5).expand()
            assert a1 == sp.Matrix([[-u * (1 + v), 1, 0, 1 + v] + [0, 1] * 5]).expand()
            E[0, 1], E[0, 2], E[0, 3] = 1 + v, u, u * v
            print("Figure 1 (x2, x3) = (u, v). H12 = 1+v, H13 = u, H14 = uv.")
        else:
            E[0, 1], E[0, 2], E[1, 2], E[2, 3] = 1, v, u, u * v
            print("Solver order (x1, x2) = (u, v). H12 = 1, H13 = v, H23 = u, H34 = uv.")
        assert H == E - E.T

        # The final trial at v = -1 demonstrates why old edges need protection.
        trials = [(0, 0), (1, 0), (1, 1)] + ([(1, -1)] if figure else [])
        previous = set()
        for alpha, beta in trials:
            vals = {u: alpha, v: beta}
            active = all(
                a1[:, 2*i:2*i+2].subs(vals) != sp.zeros(1, 2)
                and b1[2*i:2*i+2, :].subs(vals) != sp.zeros(2, 1)
                for i in range(7)
            )
            edges = {(i+1, j+1) for i in range(7) for j in range(i+1, 7) if H[i, j].subs(vals)}
            if beta == -1:
                assert not active and (1, 2) not in edges and (1, 4) in edges
            else:
                assert active and previous < edges
                previous = edges
            point = [vals.get(x, x) for x in z]
            assert M.subs(dict(zip(xs, point))).rank() == 14
            print(f"  u={alpha}, v={beta}  edges {sorted(edges)}  active={active}  "
                  f"changes needed {point.count(0)}")

    assert M.subs(dict.fromkeys(xs, 1)).det() == -1
    print("Rank 15 at (1,...,1).")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run Python with assertions enabled.")
    check(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / "chain7.json")
