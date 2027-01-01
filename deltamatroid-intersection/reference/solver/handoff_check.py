"""Small finite checks of the natural-language handoff. Standard Python 3.10+.
Every input, twist, label and partial state in each printed class is covered.
Uses only ordinary scalar determinants and integer polynomial identities.
"""
from functools import lru_cache
from itertools import product
from math import prod
import argparse


def det(matrix, p):
    # Sparse Laplace expansion on rows, preserving the column sign.
    m = len(matrix)

    @lru_cache(None)
    def sub(mask):
        if mask == 0:
            return 1
        line = matrix[m - mask.bit_count()]
        r = 0
        for j, v in enumerate(line):
            if v and mask >> j & 1:
                sign = -1 if (mask & ((1 << j) - 1)).bit_count() % 2 else 1
                r += sign * v * sub(mask ^ (1 << j))
        return r % p

    return sub((1 << m) - 1)


def reps(n, p, loops):
    coords = [(i, j) for i in range(n) for j in range(i if loops else i+1, n)]
    for weights in product(range(p), repeat=len(coords)):
        a = [[0]*n for _ in range(n)]
        for (i, j), w in zip(coords, weights):
            a[i][j] = w
            a[j][i] = -w % p
        pm = {}
        for mask in range(1 << n):
            ids = [i for i in range(n) if (mask >> i) & 1]
            pm[mask] = det([[a[i][j] for j in ids] for i in ids], p)
        for twist in range(1 << n):
            t = [i for i in range(n) if (twist >> i) & 1]
            b = [[0]*(n+len(t)) for _ in range(n+len(t))]
            orig = list(range(n))
            for j, e in enumerate(t, n):
                orig[e] = j
                b[e][j] = 1
                b[j][e] = -1
            for i, ii in enumerate(orig):
                for j, jj in enumerate(orig):
                    b[ii][jj] = a[i][j]
            yield b, [pm[x ^ twist] for x in range(1 << n)]


def expansion(n, p, a, b):
    # Coefficient indexed by the number of crossing rows taken from each pair.
    m = len(a)+len(b)
    big = [[0]*m for _ in range(m)]
    for i, x in enumerate((a, b)):
        first = (2*n, n+len(a))[i]
        dest = [2*j+i for j in range(n)]+list(range(first, first+len(x)-n))
        for row, u in zip(x, dest):
            for elt, v in zip(row, dest):
                big[u][v] = elt
    alt = [[0]*m for _ in range(2*n)]
    for i in range(2*n):
        alt[i][i^1] = 1-2*(i%2)
    out = {}
    for mask in range(1 << (2*n)):
        matrix = [alt[i] if (mask >> i) & 1 else row for i, row in enumerate(big)]
        v = det(matrix, p)
        if v:
            w = tuple(((mask >> (2*i)) & 3).bit_count() for i in range(n))
            out[w] = (out.get(w, 0)+v) % p
    return tuple(sorted((w, x) for w, x in out.items() if x))


def verify(n, p, loops):
    # Cache only equal coefficient tables with the same true optimum.
    @lru_cache(None)
    def check(tab, k):
        labels = list(product(range(p), repeat=n))
        good = 0
        for xs in labels:
            d = [0]*(2*n+1)
            for w, coef in tab:
                d[sum(w)] += coef*prod(x**e for x, e in zip(xs, w))
            first = next((j for j, x in enumerate(d) if x%p), None)
            if k < 0:
                assert first is None
            else:
                assert first is None or first >= 2*(n-k)
                good += first == 2*(n-k)
        if k >= 0:
            assert good >= p**k*(p-1)**(n-k)
            # Verify every optimal witness, every subset B of its complement,
            # and every label vector in the intermediate counting argument.
            wins = [w for w, _ in tab
                    if 1 not in w and sum(w) == 2*(n-k)]
            assert wins
            for w0 in wins:
                u = sum(1 << i for i, e in enumerate(w0) if e == 2)
                sets = {}
                for forced in range(1 << n):
                    if forced & ~u:
                        continue
                    gs = set()
                    # Forced slots use the label 1. All others are free rows.
                    candidates = [(w,coef) for w,coef in tab
                                  if all(w[i] == 2 for i in range(n) if forced >> i & 1)]
                    for xs in labels:
                        d = [0]*(2*n+1)
                        for w,coef in candidates:
                            d[sum(w)] += coef*prod(x**e for i,(x,e) in enumerate(zip(xs,w))
                                                   if not (forced >> i & 1))
                        assert not any(v % p for v in d[:2*(n-k)])
                        if d[2*(n-k)] % p:
                            gs.add(xs)
                    sets[forced] = gs
                assert len(sets[u]) == p**n and len(sets[0]) == good
                for forced, gs in sets.items():
                    for i in range(n):
                        if forced >> i & 1:
                            after = sets[forced ^ (1 << i)]
                            assert p*len(after) >= (p-1)*len(gs)
                            for xs in gs:
                                assert sum(xs[:i]+(x,)+xs[i+1:] in after
                                           for x in range(p)) >= p-1
        # Modes: 0 = in, 1 = out, 2 = free.  Other labels are arbitrary.
        other = list(product(product(range(3), range(p)), repeat=n-1))
        nonzero_b = 0
        for i in range(n):
            for context in other:
                a, b, c = parts = [[0]*(2*n+1) for _ in range(3)]
                for w, coef in tab:
                    v = coef
                    for j, (state,x) in enumerate(context):
                        e = w[j+(j>=i)]
                        if state != 2 and e != 2*state:
                            v = 0
                            break
                        v *= x**e
                    parts[w[i]][sum(w)] += v
                nonzero_b += any(x % p for x in b)
                for l in range(4*n+1):
                    assert sum(b[j]*b[l-j]-4*a[j]*c[l-j]
                               for j in range(max(0,l-2*n),min(l,2*n)+1)) % p == 0
        return nonzero_b, good

    cases = labels = tight = feasible = active_b = 0
    rows = list(reps(n, p, loops))
    for (a, fa), (b, fb) in product(rows, repeat=2):
        target = [x*y % p for x, y in zip(fa, fb)]
        k = max((i.bit_count() for i, x in enumerate(target) if x), default=-1)
        tab = expansion(n, p, a, b)
        leaf = dict(tab)
        for i, x in enumerate(target):
            assert leaf.get(tuple(0 if (i>>j)&1 else 2 for j in range(n)), 0) == x
        m, g = check(tab, k)
        cases += 1
        active_b += m
        labels += p**n
        if k >= 0:
            feasible += 1
            tight += g == p**k*(p-1)**(n-k)
    print(f'n={n} p={p} loops={loops} input_pairs={cases} root_labels={labels} '
          f'quadratics={cases*n*(3*p)**(n-1)} with_mixed_term={active_b} '
          f'feasible={feasible} tight={tight} distinct_tables={check.cache_info().misses} OK',
          flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    arg = argparse.ArgumentParser()
    arg.add_argument('--full',action='store_true')
    args = arg.parse_args()
    for case in [(2,2,True),(2,3,False),(2,5,False),(3,2,False)]:
        verify(*case)
    if args.full:
        verify(3,3,False)
