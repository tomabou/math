"""Independent finite checks for the signed extension. Run with assertions on."""
from itertools import product
from math import inf, prod
from random import Random
from functools import lru_cache
import argparse

from fields import Field, Rationals
from handoff_check import det, expansion, reps
from weighted import maximum_weight_common_set, recover_signed_in_field


def elements(n, mask):
    return tuple(i for i in range(n) if (mask >> i) & 1)


def score(w, mask):
    return sum(x for i, x in enumerate(w) if (mask >> i) & 1)


def matrices(n, p, loops):
    # The order agrees with the independent contraction and determinant tables.
    ij = [(i, j) for i in range(n) for j in range(i if loops else i+1, n)]
    for vals in product(range(p), repeat=len(ij)):
        a = [[0]*n for _ in range(n)]
        for (i,j), val in zip(ij, vals):
            a[i][j] = val
            a[j][i] = -val % p
        yield a


def true_sets(a, b, sa, sb, p):
    n = len(a)
    def ok(mat, mask):
        ids = elements(n, mask)
        return det([[mat[i][j] for j in ids] for i in ids], p) != 0
    return {x for x in range(1 << n) if ok(a, x ^ sa) and ok(b, x ^ sb)}


def order(tab, xs, u, p, force=0, keep=0):
    # tab comes from Laplace expansion, including all mixed terms.
    coeff = {}
    for exps, v in tab:
        if any((force >> i & 1 and e != 2) or (keep >> i & 1 and e != 0)
               for i, e in enumerate(exps)):
            continue
        k = sum(s*e for s, e in zip(u, exps))
        v *= prod(x**e for i, (x, e) in enumerate(zip(xs, exps)) if not force >> i & 1)
        coeff[k] = (coeff.get(k, 0) + v) % p
    return min((k for k, y in coeff.items() if y), default=inf)


def exhaustive(n, p, loops):
    masks = range(1 << n)
    rows = list(reps(n, p, loops))
    inputs = [(a, t) for a in matrices(n, p, loops) for t in masks]
    assert len(rows) == len(inputs)
    field = Field(p)
    labels = list(product(range(p), repeat=n))
    @lru_cache(None)
    def table(i, j):
        return expansion(n, p, rows[i][0], rows[j][0])

    instances = good = returned = forced = incorrect = 0
    for (i, (a, sa)), (j, (b, sb)) in product(enumerate(inputs), repeat=2):
        feasible = true_sets(a, b, sa, sb, p)
        for w in product((-1, 0, 1), repeat=n):
            instances += 1
            neg = sum(1 << h for h, v in enumerate(w) if v < 0)
            u = tuple(map(abs, w))
            tab = table(i ^ neg, j ^ neg)
            opt = max((score(w, x) for x in feasible), default=-inf)
            r = 2*(sum(max(0, v) for v in w) - opt)
            transformed = {x ^ neg for x in feasible if score(w, x) == opt}
            minimal = {y for y in transformed if not any(
                t != y and (t & y) == t for t in transformed)}
            assert bool(minimal) == bool(feasible)
            wins = 0
            for xs in labels:
                nu = order(tab, xs, u, p)
                res = recover_signed_in_field(a, b, w, elements(n, sa), elements(n, sb),
                                              field=field, labels=xs, check=True)
                assert (res is None) == (nu == inf)
                assert nu >= r
                if res is not None:
                    returned += 1
                    x = sum(1 << e for e in res)
                    assert x in feasible
                    assert 2*(sum(max(0, v) for v in w)-score(w, x)) <= nu
                    if nu == r:
                        wins += 1
                        assert score(w, x) == opt
                    elif score(w, x) != opt:
                        incorrect += 1
                for y in minimal:
                    outside = (1 << n)-1-y
                    # All intermediate states in the repaired initialization.
                    for k in masks:
                        if (k & y) == k:
                            assert order(tab, xs, u, p, force=outside, keep=k) == r
                            forced += 1
            for y in minimal:
                k = y.bit_count()
                assert wins >= p**k * (p-1)**(n-k)
            good += wins
    print(f"n={n} p={p} loops={loops} instances={instances} "
          f"label_trials={instances*len(labels)} good={good} returned={returned} "
          f"feasible_suboptimal={incorrect} initializations={forced} OK", flush=True)


def regressions():
    # Both sets are optimal. The largest witness does not satisfy the old P1.
    j = [[0, 1], [2, 0]]
    assert recover_signed_in_field(j, j, [0, 0], field=Field(3), labels=[1,1]) is None
    assert maximum_weight_common_set([], [], [], p=2, seed=3) == ()
    assert maximum_weight_common_set([[0]], [[0]], [-7], [0], [0], p=2,
                                     seed=17, error_bits=20) == (0,)
    assert maximum_weight_common_set([[0]], [[0]], [-7], [0], [], p=2,
                                     seed=17, error_bits=20) is None
    jq = [[0, 1], [-1, 0]]
    assert recover_signed_in_field(jq, jq, [5, -2], field=Rationals(),
                                   labels=[3, 7], check=True) == (0,1)
    assert recover_signed_in_field(jq, jq, [-5, 2], field=Rationals(),
                                   labels=[3, 7], check=True) == ()
    rng = Random(4157)
    for i in range(72):
        p = (2, 3, 5, 101)[i % 4]
        n = 3 + i % 5
        def matrix():
            a = [[0]*n for _ in range(n)]
            for r in range(n):
                for c in range(r + (p == 2)):
                    a[r][c] = rng.randrange(p)
                    a[c][r] = -a[r][c] % p
            return a
        a, b = matrix(), matrix()
        sa, sb = (rng.randrange(1 << n) for _ in range(2))
        if p != 2 and (sa ^ sb).bit_count() % 2 and i % 3:
            sb ^= 1
        w = [rng.choice([-4, -1, 0, 0, 1, 2, 3]) for _ in range(n)]
        if i in (0, 1, 2, 3):
            w[1] = 53 if i % 2 else -53
        feasible = true_sets(a, b, sa, sb, p)
        res = maximum_weight_common_set(a, b, w, elements(n, sa), elements(n, sb),
                                        p=p, seed=901+i, error_bits=12, check=True)
        if feasible:
            assert res is not None
            x = sum(1 << e for e in res)
            assert x in feasible and score(w, x) == max(score(w, t) for t in feasible)
        else:
            assert res is None
    print("regressions=6 seeded_weighted_cases=72 OK", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true", help="also enumerate n=2 inputs")
    args = parser.parse_args()
    regressions()
    if args.full:
        exhaustive(2, 2, True)
        exhaustive(2, 3, False)
