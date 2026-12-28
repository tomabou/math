"""Exact check of the seven-vertex crossed shell in Section 5 of the paper.

Python 3.9+, no packages. The ordered insertions are checked for the
specified source and input orders. The script does not run the Lean solver.
"""
from itertools import combinations


PAIRS = dict(C=("01", "02"), D=("03", "04"), A=("15", "01"),
             B=("05", "02"), F=("45", "01"), L=("56", "03"))
EDGE = {p + str(i): e for p, pair in PAIRS.items() for i, e in enumerate(pair)}
SOURCES = {"s" + i: "o" + i for i in "056"}
GRAPH = EDGE | SOURCES
TARGET = 5
VERTICES = "o0123456"


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def slots(pairs):
    return {p + str(i) for p in pairs for i in range(2)}


def subsets(seq):
    return (set(c) for i in range(len(seq) + 1) for c in combinations(seq, i))


def forest(edges):
    component = {x: x for x in VERTICES}
    for edge in edges:
        a, b = (component[x] for x in GRAPH[edge])
        if a == b:
            return False
        component = {v: b if c == a else c for v, c in component.items()}
    return True


def greedy(order):
    answer = set()
    for key in order:
        trial = answer | {key}
        if forest(slots(trial)):
            answer = trial
    return answer


def parity_sum(groups):
    answer = set()
    for group in groups:
        answer ^= group
    return answer


def fundamental():
    j = set("CD")
    tree = slots(j) | SOURCES.keys()
    keys = [tuple(sorted(tuple(sorted(edge)) for edge in pair)) for pair in PAIRS.values()]
    check(len(set(keys)) == len(PAIRS) and all(u != v for u, v in keys), "distinct pair types")
    check(all(a != b for a, b in EDGE.values()) and set("".join(EDGE.values())) == set(VERTICES[1:]),
          "no loops or isolated vertices")
    check(forest(tree) and len(tree) == 7, "completion")
    check(greedy(PAIRS) == j, "initial greedy")
    best = [v for v in subsets(PAIRS) if len(v) > len(j) and forest(slots(v))]
    check(best == [set("BFL")] and len(j ^ best[0]) == TARGET, "unique improvement")
    check(greedy(reversed(PAIRS)) == best[0], "descending test")
    n = 4 * 7
    check(n > 2 * 4 * len(best[0]) + 2, "four-copy initial stopping test")
    check(n**3 < TARGET**13 and TARGET**2000 <= n**999, "four-copy J3")
    check(n // TARGET**2 == 1 and TARGET**64 <= n**63, "four-copy cap")
    k = {(x, y): 0 for x in GRAPH for y in GRAPH}
    for x in tree:
        for y in GRAPH.keys() - tree:
            k[x, y] = k[y, x] = int(forest(tree - {x} | {y}))
    return k


def replay(k0):
    k = k0.copy()
    block = {x: {x} if x in SOURCES else slots(x[0]) for x in GRAPH}
    rep = {x: {x} for x in GRAPH}
    path = {x: [x] for x in SOURCES}
    scan = [list(SOURCES), [], [], []]
    pred = {}
    unseen = set(PAIRS)
    cuts = []

    def contacts(day):
        return [(x, y) for level in range(day // 2 + 1, day + 1)
                for x in scan[level] for y in scan[day - level]
                if k[x, y] and y not in block[x]]

    def grow(day):
        found = []
        for x in scan[day]:
            for key in PAIRS:
                if key not in unseen:
                    continue
                heads = [z for z in slots(key) if k[x, z]]
                if not heads:
                    continue
                check(len(heads) == 1, "unexpected immediate insertion")
                g, = heads
                h, = slots(key) - {g}
                unseen.remove(key)
                path[h] = path[x] + [g, h]
                scan[day + 1].append(h)
                pred[g] = x
                found.append((x, g))
        return found

    def level(x):
        if x in path:
            return sum(u in EDGE for u in path[x]) // 2
        return TARGET - level(pred[x])

    def fresh(x, y, g, h, bud, tip):
        check(contacts(3) == [(x, y)], "current Join")
        c = path[x][0]
        check(c == path[y][0] == "s0", "source")
        left, right = path[x][1:], path[y][1:]
        a = set().union(*(block[z] for z in left))
        b = set().union(*(block[z] for z in right))
        check(a.isdisjoint(b) and (left[0], right[0]) == (g, h), "last common block")
        u = a | b
        l = {z for z in rep.keys() - u if k[z, g]}
        d = {z for z in u if k[z, c]}
        check(d == {g, h}, "heads")
        for v in l:
            for w in d:
                k[v, w] ^= 1
                k[w, v] ^= 1
        for z in rep.keys() | {bud, tip}:
            k[bud, z] = k[z, bud] = int(z in l)
            k[tip, z] = k[z, tip] = int(z in d)
        k[bud, tip] = k[tip, bud] = 1
        rep[bud], rep[tip], rep[g], rep[h] = rep[g], set(), set(), rep[g] ^ rep[h]
        for z in u | {bud, tip}:
            block[z] = u | {bud, tip}
        cuts.append(u | {tip})
        for route in path.values():
            if u.intersection(route):
                check(route[0] == c, "prefix")
                route[1:1] = [bud, tip]
        path[tip] = [c, bud, tip]
        pred[bud] = c
        for z in u:
            if pred.get(z) == c:
                pred[z] = tip
        for end, other in ((x, y), (y, x)):
            for i, z in enumerate(path[end][3:], 3):
                if z in path:
                    continue
                path[z] = path[other] + path[end][i + 1:][::-1] + [z]
                check(level(z) == 3 - level(pred[z]), "new level")
                if z != g:
                    scan[level(z)].append(z)
        for (v, w), value in k.items():
            if w not in block[v]:
                expected = sum(k0[a, b] for a in rep[v] for b in rep[w]) % 2
                check(value == expected, "external contacts")

    check(grow(0) == [("s0", "A0"), ("s0", "B0"), ("s0", "F0"), ("s5", "L0")], "first Grow")
    check(not contacts(1), "first Join")
    check(grow(1) == [("A1", "C0"), ("L1", "D0")], "second Grow")
    fresh("C1", "B1", "A0", "B0", "xi", "tau")
    check(scan[2] == ["C1", "D1", "C0"], "level two")
    fresh("C0", "F1", "xi", "F0", "b", "t")
    check(not contacts(3) and scan[3] == ["B0", "F0"], "second Join")
    check(cuts == [slots("ABC") | {"tau"}, slots("ABCF") | {"t", "xi", "tau"}], "cuts")
    check(path["F0"] == "s0 b t xi tau B0 B1 C1 C0 F1 F0".split(), "terminal path")
    for route in path.values():
        check(len(route) == len(set(route)), "simple path")
        check(all(k[a, b] for a, b in zip(route[::2], route[1::2])), "path edge")
    f = {x: level(x) for x in rep}
    for (x, y), value in k.items():
        if value:
            date = 3 if {x, y} <= cuts[-1] else TARGET
            check(f[x] + f[y] >= date, "pricing")
    check(f["B0"] == f["F0"] == f["xi"] == 3 and f["t"] == 0, "projected level")
    return k, rep, f, cuts[-1]


def matchings(k, names):
    if not names:
        yield set()
        return
    x = min(names)
    for y in sorted(names - {x}):
        if k[x, y]:
            for rest in matchings(k, names - {x, y}):
                yield rest | {frozenset([x, y])}


def edge_set(text):
    return {frozenset(item.split("-")) for item in text.split()}


def check_cofactor(k0, k, rep, f, shell):
    hidden = {"xi", "tau", "t"}
    for q in subsets("ABCF"):
        local = slots(q) | hidden
        w = {z for z in local if len(list(matchings(k, local - {z}))) % 2}
        answer = parity_sum(rep[z] for z in w if f[z] == len(q))
        check(len(answer) <= 2 and answer <= shell, "projected support")
        if q == set("CBF"):
            actual = {frozenset([v, z]) for v in local for z in local if k[v, z]}
            check(actual == edge_set("C0-F1 C1-B1 B0-tau tau-xi xi-t t-F0"), "local matrix")
            check(w == {"B0", "F0", "xi"}, "three cofactor entries")
            for z in local:
                check(len(list(matchings(k, local - {z}))) == int(z in w), "actual multiplicity")
            check(k["xi", "tau"] == 1, "earlier auxiliary pivot")
            rem = local - {"xi", "tau"}
            reduced = {frozenset([a, b]) for a in rem for b in rem
                       if k[a, b] ^ (k[a, "xi"] * k["tau", b]) ^ (k[a, "tau"] * k["xi", b])}
            check(reduced == edge_set("C0-F1 C1-B1 B0-t t-F0"), "earlier auxiliary elimination")
            check(rep["B0"] == {"A0", "B0"} and rep["F0"] == {"A0", "F0"} and not rep["xi"],
                  "two difference positions and a retired bud")
            check(answer == {"B0", "F0"}, "two original coordinates")
            check(k0["D1", "F0"] and not k0["D1", "B0"], "tree contact")
            check(not k["D1", "B0"] and k["D1", "F0"], "trial order")
    whole = slots("CDBFL") | hidden | {"b", "s0", "s5"}
    check({a for a in whole if k[a, "D1"]} == {"F0"}, "forced crossing")
    expected = edge_set("C0-F1 C1-B1 B0-tau xi-t D1-F0 b-s0 L0-s5 D0-L1")
    check(list(matchings(k, whole)) == [expected], "unique augmented matching")
    crossing = {edge for edge in expected if len(edge & shell) == 1}
    check(crossing == edge_set("D1-F0"), "one crossing")
    check(len(list(matchings(k0, whole - hidden - {"b"}))) % 2 == 1, "initial exchange")


if __name__ == "__main__":
    original = fundamental()
    check_cofactor(original, *replay(original))
    print("PASS. 64 selections, 16 local cofactors, 2 fresh merges, 1 crossing.")
    print("Level 3 support B0, xi, F0. Original coordinates B0, F0.")

