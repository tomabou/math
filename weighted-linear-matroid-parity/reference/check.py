"""Verification by exhaustive enumeration of all candidate bases on small inputs."""

from itertools import combinations
from random import Random
from collections import Counter
import argparse
from parity import Search, solve


def rank(rows, prime):
    pivots = {}
    for row in rows:
        v = [x % prime for x in row]
        for k in range(len(v)):
            if v[k] == 0:
                continue
            if k not in pivots:
                t = pow(v[k], -1, prime)
                pivots[k] = [(t * x) % prime for x in v]
                break
            v = [(x - v[k] * y) % prime for x, y in zip(v, pivots[k])]
    return len(pivots)


def expected(A, costs, p):
    m = len(A)
    if m % 2:
        return None
    cols = list(zip(*A))
    candidates = []
    for J in combinations(range(len(costs)), m // 2):
        chosen = [cols[2 * i + k] for i in J for k in (0, 1)]
        if rank(chosen, p) == m:
            candidates.append((sum(costs[i] for i in J), sum(1 << i for i in J), J))
    return list(min(candidates)[2]) if candidates else None


def random_input(rand, trial):
    m = rand.choice((2, 4, 4, 6, 6, 8, 10))
    g = m // 2 + rand.randrange(0, 5)
    p = rand.choice((2, 2, 3, 5, 7))
    kind = trial % 5
    while True:
        if kind == 0:
            # A graphic example from a matching instance, allowing loops.
            A = [[0] * (2 * g) for _ in range(m)]
            perm = rand.sample(range(2 * g), 2 * g)
            for j, i in enumerate(perm):
                A[j if j < m else rand.randrange(m)][i] = 1
        else:
            A = [
                [
                    rand.randrange(p) if kind != 1 or rand.randrange(3) == 0 else 0
                    for _ in range(2 * g)
                ]
                for _ in range(m)
            ]
        if rank(A, p) == m:
            break
    limit = rand.choice((0, 1, 6, 50))
    w = [rand.randint(-limit, limit) for _ in range(g)]
    return A, w, p


def check(case, counts):
    A, w, p = case
    S = Search(A, w, p, trace=True)
    want = expected(A, w, p)
    try:
        got = S.run()
        assert got == want, (got, want)
    except Exception:
        print("input", case, "\ntrace", S.history, flush=True)
        raise
    counts.update(S.events)
    counts["tested"] += 1
    counts["infeasible"] += want is None


def binary_cases():
    """All full-rank 4 by 4 binary matrices with each of three cost vectors."""
    for code in range(1 << 16):
        A = [[(code >> (4 * i + j)) & 1 for j in range(4)] for i in range(4)]
        if rank(A, 2) == 4:
            for w in ([0, 0], [-1, 3], [3, -1]):
                yield A, w, 2


def examples():
    """Boundary cases, the example in Section 2, and a vanishing entry in Section 6."""
    assert solve([], [], 2) == []
    assert solve([[1, 0]], [5], 3) is None
    assert solve([[1, 1, 0, 0], [0, 0, 1, 1]], [0, 0], 2) is None
    A = [
        [1, 0, 1, 0, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0, 1, 0],
        [0, 0, 0, 1, 1, 0, 0, 0],
        [0, 0, 0, 0, 0, 1, 0, 1],
    ]
    search = Search(A, [-5, -4, 4, 1], 3, trace=True)
    assert search.run() == [1, 3]
    assert [
        (t, selected) for kind, t, selected in search.history if kind == "augment"
    ] == [(-5, (0,)), (2, (1, 3))]
    A = [[1, 0, 1, 1], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]]
    search = Search(A, [0, 0], 2, trace=True)
    assert search.run() == [0, 1]
    assert search.events["cancellation"] == 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O. The tests rely on assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=1000)
    parser.add_argument("--seed", type=int, default=4321)
    parser.add_argument(
        "--binary4", action="store_true", help="also check all 60,480 binary cases"
    )
    args = parser.parse_args()
    if args.trials < 0:
        parser.error("--trials must be nonnegative")
    examples()
    rand = Random(args.seed)
    totals = Counter()
    for i in range(args.trials):
        check(random_input(rand, i), totals)
    print("random", dict(sorted(totals.items())), flush=True)
    if args.binary4:
        totals = Counter()
        for case in binary_cases():
            check(case, totals)
        assert totals["tested"] == 60480
        print("binary4", dict(sorted(totals.items())))
