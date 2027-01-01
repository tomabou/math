"""Independent determinant expansion and adversarial tests for rank2.py.

Randomness generates test inputs only. For ground truth we enumerate all minor
orders, permutations and polynomial coefficients without rank / PIT routines.
Run python verify.py --full for the larger suite, including small fields.
"""
import argparse
from collections import Counter
from itertools import combinations, permutations, product
from random import Random
from time import monotonic
from unittest.mock import patch
import json

from examples import chain, cancellation, delayed_edge, linearize, make_transfer, staircase
from rank2 import Field, Solver, symbolic_rank


def determinant(A, terms, I, J, prime):
    m = len(terms)
    poly = {}
    for p in permutations(J):
        inv = sum(i > j for k, i in enumerate(p) for j in p[k+1:])
        partial = {(0,)*m: (-1)**inv}
        for r, c in zip(I, p):
            out = {}
            for ex, coeff in partial.items():
                if A[r][c]:
                    out[ex] = out.get(ex, 0) + coeff*A[r][c]
                for k, B in enumerate(terms):
                    if B[r][c]:
                        z = ex[:k] + (ex[k]+1,) + ex[k+1:]
                        out[z] = out.get(z, 0) + coeff*B[r][c]
            partial = out
            if not out:
                break
        for z, coeff in partial.items():
            poly[z] = poly.get(z, 0) + coeff
    return {z: c % prime if prime else c for z, c in poly.items()
            if (c % prime if prime else c)}


def oracle(A, terms, prime):
    n, p = len(A), len(A[0])
    for r in range(min(n, p), 0, -1):
        for I in combinations(range(n), r):
            for J in combinations(range(p), r):
                if determinant(A, terms, I, J, prime):
                    return r
    return 0


def check_solution(A, terms, prime, out):
    expected = oracle(A, terms, prime)
    assert out['rank'] == expected, (A, terms, prime, expected, out)
    rows, cols = out['rows'], out['columns']
    assert len(rows) == len(cols) == len(set(rows)) == len(set(cols)) == expected
    assert all(0 <= i < len(A) for i in rows) and all(0 <= j < len(A[0]) for j in cols)
    assert out['characteristic'] == prime and len(out['assignment']) == len(terms)
    poly = determinant(A, terms, rows, cols, prime)
    assert all(all(e <= 2 for e in z) for z in poly)
    # The final three-element grid is 0,1,2 or 0,1,z. For F2 use a
    # polynomial accumulator and reduce it modulo the printed modulus.
    vals = out['assignment']
    if not prime:
        assert all(x in ("0", "1", "2") for x in vals)
        assert sum(c * prod_int(int(x)**k for x, k in zip(vals, ex))
                   for ex, c in poly.items()) != 0
    else:
        mod = out['modulus_coefficients']
        assert mod[-1] == 1 and all(0 <= c < prime for c in mod)
        for x in vals:
            assert len(x) == len(mod)-1 and all(0 <= a < prime for a in x)
            if prime == 2:
                assert len(x) >= 2 and x[0] + x[1] <= 1 and not any(x[2:])
            else:
                assert x[0] <= 2 and not any(x[1:])
        acc = Counter()
        for ex, c in poly.items():
            degree = 0
            for x, k in zip(vals, ex):
                assert all(v == 0 for v in x[2:])
                if len(x) >= 2 and x[1]:
                    assert x[0] == 0 and x[1] == 1
                    degree += k
                else:
                    c *= x[0]**k
            acc[degree] += c
        for d in range(max(acc, default=0), len(mod)-2, -1):
            q = acc[d] % prime
            for i, c in enumerate(mod):
                acc[d-len(mod)+1+i] -= q*c
        assert any(v % prime for v in acc.values())


def prod_int(factors):
    p = 1
    for x in factors:
        p *= x
    return p


def rand_case(rng, trial):
    n, p = rng.randint(1, 5), rng.randint(1, 5)
    m = rng.randint(0, 4)
    def scalar():
        return rng.choice((-2, -1, 0, 0, 0, 1, 2))
    def zeros():
        return [[0]*p for _ in range(n)]
    def matrix():
        return [[scalar() for _ in range(p)] for _ in range(n)]
    def update():
        C = zeros()
        for _ in range(rng.choice((1, 2, 2))):
            U, V = [scalar() for _ in range(n)], [scalar() for _ in range(p)]
            for i, j in product(range(n), range(p)):
                C[i][j] += U[i]*V[j]
        return C
    def skew():
        v, w = [scalar() for _ in range(n)], [scalar() for _ in range(n)]
        return [[v[i]*w[j]-w[i]*v[j] for j in range(n)] for i in range(n)]
    if trial % 6 == 0:
        p = n = rng.choice((3, 5))
        return skew(), [skew() for _ in range(m)]
    A = matrix() if trial % 3 else zeros()
    terms = [update() for _ in range(m)]
    if trial % 6 == 1 and n >= 2:
        for B in [A]+terms:
            B[-1] = [2*x for x in B[0]]
    return A, terms


def check_small_support(prime, fast):
    """A five-block path whose first nonzero bordered minor is at a pole."""
    dims = (1, 2, 1, 1, 2, 1)
    support = (0, 1, 3, 4, 5)
    path = (0, 2, 4, 6, 7)
    n = sum(dims)
    F = Field(len(dims), prime, fast=fast)
    C = [[0]*n for _ in range(n)]
    C[0][0] = 1
    for i, j in zip(path, path[1:]):
        C[j][i] = 1
    T = make_transfer((C, [0]*(n-1)+[1], [1]+[0]*(n-1), dims), F)
    # The transfer equals prod(x[i] for i in support) / (1 - x[0]).
    assert T.shift(T.embed(support, (F.one,)*5)) is None
    with patch.object(T, "embed", wraps=T.embed) as embed:
        y = Solver()._small(T)
        embed.assert_called_once_with(support, (F.one,)*5)
    c = F.point(2)
    assert y == T.embed(support, (c,)*5)
    value, _ = T.shift(y)
    assert value * (F.one - c) == c**5 != 0


def stress_transfers(prime, fast, full):
    counts = Counter()
    for m in range(6, 10 if full else 7):
        F = Field(m, prime, fast=fast)
        for function in (chain, staircase, cancellation):
            data = function(m)
            T = make_transfer(data, F)
            solver = Solver()
            y = solver.solve(T)
            if function == cancellation:
                assert y is None
            else:
                value, _ = T.shift(y)
                expect = prod_int(y)
                if function == chain:
                    expect = -expect**2
                    assert solver.counts["graph_grows"] >= m-5
                assert value == expect and value != 0
            counts.update(solver.counts)
            counts['transfer_examples'] += 1
        # All input blocks are visible from the start; only the last
        # output is visible. Opposite-order cancellation is checked above.
        # Make all direct scalar terms zero without disconnecting reachability.
        C2 = [[0]*(2*m) for _ in range(2*m)]
        for i in range(m-1):
            C2[2*i+3][2*i+1] = 1
        C2[1][0] = 1
        T = make_transfer((C2, [0]*(2*m-1)+[1], [1,0]*m, (2,)*m), F)
        solver = Solver()
        y = solver.solve(T)
        assert T.shift(y)[0] != 0 and solver.counts["output_grows"] == m-1
        counts.update(solver.counts)
        counts["output_examples"] += 1
    for fun in (chain, cancellation):
        data = linearize(fun(6))
        out = symbolic_rank(**data, prime=prime, fast=fast)
        assert out["rank"] == (13 if fun == chain else 12)
        counts["large_pencils"] += 1
    if full:
        T = make_transfer(delayed_edge(4), Field(6, prime, fast=fast))
        # At regular points on this three-value grid the missing pair
        # appears exactly when all four intermediate vertices are used.
        seen = False
        for v in product((T.F.zero, T.F.one, T.F.point(2)), repeat=4):
            trial = T.shift(T.embed((0, 1, 2, 3), v))
            if trial is None:
                continue
            value, moved = trial
            appeared = (4, 5) in moved.edges()
            assert value == 0 and appeared == all(x != 0 for x in v)
            seen |= appeared
        assert seen
        # Disable the sufficient zero test to exercise the edge probes.
        solver = Solver(shortcuts=False)
        assert solver.solve(T) is None
        counts.update(solver.counts)
        counts["delayed_examples"] += 1
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    if not __debug__:
        parser.error("Run Python with assertions enabled.")
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--cases", type=int)
    parser.add_argument("--stdlib", action="store_true")
    parser.add_argument("--report")
    args = parser.parse_args()
    start = monotonic()
    full, fast = args.full, not args.stdlib
    fields = [0, 2, 3, 5, 101] if full and fast else [0]
    count = args.cases if args.cases is not None else (400 if full else 40)
    results = {}
    for prime in fields:
        rng = Random(20261226)
        counter = Counter()
        check_small_support(prime, fast)
        for trial in range(count):
            A, terms = rand_case(rng, trial)
            out = symbolic_rank(A, terms, prime=prime, shortcuts=trial%2 == 0, fast=fast)
            check_solution(A, terms, prime, out)
            counter['expanded_instances'] += 1
            counter['rank_augmentations'] += len(out["rank_history"])-1
        counter.update(stress_transfers(prime, fast, full))
        results[str(prime)] = dict(counter)
        print("PASS", prime, dict(counter), flush=True)
    # Distinguish formal rank from rank over the input field.
    if 2 in fields:
        A, terms = [[0, 0], [0, 1]], [[[1, 0], [0, 1]]]
        out = symbolic_rank(A, terms, prime=2)
        check_solution(A, terms, 2, out)
        assert out["rank"] == 2 and out["assignment"][0][1] == 1
    try:
        symbolic_rank([[0]*3 for _ in range(3)], [[[1,0,0],[0,1,0],[0,0,1]]])
    except ValueError:
        pass
    else:
        raise AssertionError("rank-three term must be rejected")
    print("All checks passed in %.2f s" % (monotonic()-start))
    if args.report:
        with open(args.report, "w", encoding="utf-8") as f:
            json.dump({"seed": 20261226, "passed": True, "by_characteristic": results},
                      f, indent=2)
            f.write("\n")


if __name__ == "__main__":
    main()
