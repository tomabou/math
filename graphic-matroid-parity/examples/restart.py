"""One connected graph, three legal choices for a length-seven batch.

Run with Python 3.9 or later. No other files or packages are required.
The script verifies specified choices in the mathematical algorithm.
It does not predict the order of the compiled Lean solver.
"""

import argparse
from functools import lru_cache
from itertools import combinations


def check(test, description):
    if not test:
        raise AssertionError(description)


# The first fifteen labels are the example in TwoUpdates.md with U0 = 3d.
CORE = {
    "C": ("01", "02"), "D": ("03", "04"), "G": ("07", "06"),
    "X": ("0a", "0b"), "Z": ("0c", "0d"), "V": ("0e", "0f"),
    "A": ("65", "1a"), "B": ("65", "02"), "F": ("05", "03"),
    "E": ("04", "01"), "L": ("58", "07"), "Y": ("0b", "0c"),
    "U": ("3d", "0e"), "W": ("gh", "0f"), "N": ("ij", "0a"),
}
SPOKES = {f"P{j}": (("0", f"u{2*j-1}"), ("0", f"u{2*j}")) for j in range(1, 41)}
BRIDGES = {"Rg": (("0", "g"), ("u1", "u3")), "Ri": (("0", "i"), ("u5", "u7"))}
PAIRS = CORE | SPOKES | BRIDGES
# The final character of a slot name specifies its edge, e.g. P11 is the second edge of P1.
EDGES = {p + str(i): tuple(e) for p, pair in PAIRS.items() for i, e in enumerate(pair)}
SOURCES = {"s" + v: ("o", v) for v in "058ghij"}
ENDS = EDGES | SOURCES
VERTICES = {v for e in EDGES.values() for v in e}
START = set("CDGXZV")
CLOSED = set("GXZBEUW")
OPEN = set("CDGAYUW")
WIN = set("BFELYUWN")
LENGTH = 7

# The first ordering matches Tests/Nineteen.lean followed by u1,...,u80.
NUMERIC = list("012345678abcdefghij") + [f"u{i}" for i in range(1, 81)]
LAST = "058ghij"
PRESCRIBED = [v for v in NUMERIC if v not in LAST] + list(LAST)


def slots(labels):
    return {p + i for p in labels for i in "01"}


TREE = slots(START | SPOKES.keys()) | SOURCES.keys()


def scan(names, require_forest):
    # Edges are occurrences, so a second parallel edge closes a cycle.
    parent = {}

    def find(v):
        while v in parent:
            v = parent[v]
        return v

    for name in names:
        u, v = ENDS[name]
        a, b = find(u), find(v)
        if a != b:
            parent[a] = b
        elif require_forest:
            return False
    if require_forest:
        return True
    return {v: find(v) for v in VERTICES}


def forest(names):
    return scan(names, True)


def components(names):
    return scan(names, False)


def greedy(order):
    labels = set()
    for p in order:
        if forest(slots(labels | {p})):
            labels.add(p)
    return labels


def ordered_roots(chosen, order):
    # The final occurrence of a component in an ascending scan is its maximum.
    part = components(slots(chosen))
    roots = {}
    for v in order:
        roots[part[v]] = v
    return [v for v in order if roots[part[v]] == v]


def input_checks():
    n, m = len(VERTICES), len(PAIRS)
    check((n, m) == (99, 57), "active vertices and labels")
    keys = [tuple(sorted(tuple(sorted(e)) for e in pair)) for pair in PAIRS.values()]
    check(len(set(keys)) == m and all(a != b for a, b in keys), "distinct pair types")
    check(all(u != v for u, v in EDGES.values()), "no loops")
    added = slots(SPOKES.keys() | BRIDGES.keys())
    added_keys = {tuple(sorted(EDGES[x])) for x in added}
    original_keys = {tuple(sorted(EDGES[x])) for x in slots(CORE)}
    check(len(added_keys) == len(added) and not (added_keys & original_keys), "new edges")
    check(len(set(components(EDGES).values())) == 1, "connected")
    check(forest(TREE) and len(TREE) == n, "completed tree")
    check(n**3 < LENGTH**13 and LENGTH**2000 <= n**999, "J3 range")
    check(n // LENGTH**2 == 2 and 2**160 * LENGTH**64 <= n**63 < 3**160 * LENGTH**64,
          "cap two")
    up, down = greedy(PAIRS), greedy(reversed(PAIRS))
    check(up == START | SPOKES.keys(), "increasing greedy")
    check(down == WIN | (SPOKES.keys() - {"P1", "P3"}) | BRIDGES.keys(), "decreasing greedy")
    check(m > len(down) and n > 2*len(down) + 2, "size check misses")
    for chosen in up, down:
        part = components(slots(chosen))
        check(any(part[u] != part[v] for u, v in EDGES.values()), "span check misses")
    check(ordered_roots(up, NUMERIC) == list("58ghij") + ["u80"], "numerical roots")
    check(ordered_roots(up, PRESCRIBED) == list(LAST), "prescribed roots")
    after = CLOSED | SPOKES.keys()
    check(ordered_roots(after, NUMERIC) == list("8hij") + ["u80"], "numerical roots after U0")
    check(ordered_roots(after, PRESCRIBED) == list("58hij"), "roots after U0")
    print("The connected input retains n=99, m=57. J3 assigns cap 2 at length 7.")
    print("Increasing and decreasing scans take 46 and 48 pairs. Size and span checks miss.")


def optimum_checks():
    # Each of these two disjoint triples contains all edges of a triangle.
    # Thus no feasible mask takes more than 2 + 2 + 36 padding labels.
    for triple in [("P1", "P2", "Rg"), ("P3", "P4", "Ri")]:
        check(not forest(slots(triple)), "padding triangle")
    # Restriction to the core is hereditary. Enumerating all its masks now
    # suffices to bound any gain, even though the full graph is connected.
    counts = [0] * (len(CORE) + 1)
    distances = []
    for size in range(len(CORE) + 1):
        for labels in combinations(CORE, size):
            selected = set(labels)
            if forest(slots(selected)):
                counts[size] += 1
                if size == 7:
                    distances.append(len(START ^ selected))
                if size >= 8:
                    check(selected == WIN, "only possible optimum on the core")
    check(counts[7] == 33 and counts[8] == 1 and min(distances) == 7, "nearest gain")
    check(sorted(distances) == [7]*4 + [9]*9 + [11]*10 + [13]*10, "distance distribution")
    check(len(START ^ WIN) == 14, "distance to optimum")
    for first, difference in [(CLOSED, 7), (OPEN, 9)]:
        check(len(first) == len(START) + 1 and len(START ^ first) == 7, "first gain")
        check(len(first ^ WIN) == difference, "distance from the first gain")
    for core in [START, CLOSED, OPEN, WIN]:
        check(forest(slots(core | SPOKES.keys())), "feasibility with all forty spoke pairs")
    # A maximum must take WIN, all 36 remaining spokes and two labels per triple.
    all_labels = WIN | SPOKES.keys() | BRIDGES.keys()
    masks = {frozenset(all_labels - {p, q}) for p in ("P1", "P2", "Rg")
             for q in ("P3", "P4", "Ri")}
    check(len(masks) == 9 and all(len(s) == 48 and forest(slots(s)) for s in masks),
          "all maximum selections")
    print("The core has 33 seven-pair forests. Four attain the minimum distance 7.")
    print("The core has one eight-pair forest. The full graph has nine optimal masks.")


def fundamental(tree):
    # A tree row is one exactly when swapping those two columns keeps a tree.
    k = {(x, y): 0 for x in ENDS for y in ENDS}
    for x in tree:
        for y in EDGES.keys() - tree:
            k[x, y] = k[y, x] = int(forest((tree - {x}) | {y}))
    return k


class Search:
    """Replay the initial three rounds and the later length test.

    For the specified orders every discovery has a unique entrance. Both
    insertions use s0 as their last common block. The code checks these
    properties directly. The later search from CLOSED needs no insertions.
    """

    def __init__(self, tree=TREE):
        self.k0 = fundamental(tree)
        roots = [x for x in SOURCES if x in tree]
        self.k = self.k0.copy()
        self.block = {x: slots([x[:-1]]) if x in EDGES else {x} for x in ENDS}
        self.rep = {x: {x} for x in ENDS}
        self.seen = set()
        self.path = {x: [x] for x in roots}
        self.pred = {}
        self.scan = [roots] + [[] for _ in range(LENGTH)]
        self.cuts = []

    def level(self, x):
        if x in self.path:
            return sum(z in EDGES for z in self.path[x]) // 2
        if x in self.pred:
            return LENGTH - self.level(self.pred[x])
        check(x in EDGES and x[:-1] not in self.seen, "unseen central record")
        return 4

    def grow(self, level, expected):
        found = []
        for c in self.scan[level]:
            for p in PAIRS:
                if p in self.seen:
                    continue
                first, second = p + "0", p + "1"
                if not self.k[c, first]:
                    first, second = second, first
                if self.k[c, first]:
                    check(not self.k[c, second], "unique entry on discovery")
                    self.seen.add(p)
                    self.pred[first] = self.pred[second] = c
                    self.path[second] = self.path[c] + [first, second]
                    self.scan[level + 1].append(second)
                    found.append((c, first))
        check(found == expected, f"round {level} discoveries: {found}")

    def eligible(self, date):
        return [(x, y) for d in range(date//2 + 1, date + 1)
                for x in self.scan[d] for y in self.scan[date-d]
                if y not in self.block[x] and self.k[x, y]]

    def insert(self, date, x, y, g, h, bud, tip):
        check(self.eligible(date) == [(x, y)], f"unique eligible Join on date {date}")
        check(self.path[x][0] == self.path[y][0] == "s0", "common source")
        left, right = self.path[x][1:], self.path[y][1:]
        a = set().union(*(self.block[z] for z in left))
        b = set().union(*(self.block[z] for z in right))
        check(a.isdisjoint(b) and (left[0], right[0]) == (g, h), "two arms")
        region = a | b
        outside = {z for z in self.rep.keys() - region if self.k[z, g]}
        inside = {z for z in region if self.k[z, "s0"]}
        check(inside == {g, h}, "two entry positions")
        # Update the old matrix by the symmetric rank-two correction.
        for u in outside:
            for v in inside:
                self.k[u, v] ^= 1
                self.k[v, u] ^= 1
        for z in self.rep.keys() | {bud, tip}:
            self.k[bud, z] = self.k[z, bud] = int(z in outside)
            self.k[tip, z] = self.k[z, tip] = int(z in inside)
        self.k[bud, tip] = self.k[tip, bud] = 1
        self.rep[bud] = self.rep[g]
        self.rep[h] = self.rep[h] ^ self.rep[g]
        self.rep[g], self.rep[tip] = set(), set()
        self.cuts.append((date, region | {tip}))
        merged = region | {bud, tip}
        for z in merged:
            self.block[z] = merged
        for path in self.path.values():
            if region.intersection(path):
                check(path[0] == "s0", "splice after the common source")
                path[1:1] = [bud, tip]
        self.path[tip], self.pred[bud] = ["s0", bud, tip], "s0"
        for z in region:
            if self.pred.get(z) == "s0":
                self.pred[z] = tip
        # The retiring head g is skipped. No two other new labels at
        # this insertion enter the same scan list.
        added = set()
        for end, other in ((x, y), (y, x)):
            arm = self.path[end]
            for i, z in enumerate(arm[3:], 3):
                if z in self.path:
                    continue
                self.path[z] = self.path[other] + arm[i+1:][::-1] + [z]
                d = self.level(z)
                check(d == date - self.level(self.pred[z]), "level after splicing")
                if z != g:
                    check(d not in added, "distinct new scan levels")
                    added.add(d)
                    self.scan[d].append(z)
        check(not self.eligible(date), "no remaining Join")

    def freeze(self):
        self.grow(0, [("s0", "A0"), ("s0", "B0"), ("s0", "F0"),
                      ("s0", "Rg0"), ("s0", "Ri0"), ("s5", "L0"),
                      ("sg", "W0"), ("si", "N0")])
        check(not self.eligible(1), "no Join in round zero")
        self.grow(1, [("A1", "C0"), ("A1", "X0"), ("F1", "D0"),
                      ("Rg1", "P10"), ("Rg1", "P20"), ("Ri1", "P30"), ("Ri1", "P40"),
                      ("L1", "G0"), ("W1", "V1")])
        self.insert(3, "C1", "B1", "A0", "B0", "xi", "tau")
        self.grow(2, [("X1", "Y0"), ("D1", "E0"), ("V0", "U1")])
        self.insert(5, "E1", "C0", "F0", "xi", "p", "q")
        self.shell = slots("ABCDEF") | {"xi", "tau", "q"}
        check(self.cuts == [(3, slots("ABC") | {"tau"}), (5, self.shell)], "nested shells")
        check(self.level("q") == self.level("tau") == 0, "both tip levels")
        check(self.rep["xi"] == {"A0", "F0"}, "final representative")
        check(next(x for x in self.scan[1] if x in self.shell) == "A1", "first low shell choice")
        check(self.scan[4] == ["D0"] and self.scan[5] == ["xi"], "terminal choices")
        for path in self.path.values():
            check(len(path) % 2 == 1, "complete pairs on a path")
            check(len(path) == len(set(path)), "simple search path")
            check(all(self.k[x, y] for x, y in zip(path[::2], path[1::2])), "path contacts")
            for a, b in zip(path[1::2], path[2::2]):
                check({a, b} in ({"xi", "tau"}, {"p", "q"}) or
                      (a in EDGES and b in EDGES and a[:-1] == b[:-1]), "mates")
        self.levels = {x: self.level(x) for x in self.rep}
        for (x, y), bit in self.k.items():
            if y not in self.block[x]:
                physical = sum(self.k0[i, j] for i in self.rep[x] for j in self.rep[y]) % 2
                check(bit == physical, "exterior contact")
            if bit:
                date = next((d for d, shell in self.cuts if {x, y} <= shell), LENGTH)
                check(self.levels[x] + self.levels[y] >= date, "contact price")
        print("Three rounds on all 57 pairs. Insertions at dates 3 and 5.")


def pfaffian(k):
    """Expand on the first remaining position over the binary field."""
    @lru_cache(None)
    def pf(vertices):
        if not vertices:
            return 1
        x = min(vertices)
        return sum(pf(vertices - {x, y}) for y in vertices - {x} if k[x, y]) % 2
    return pf


def check_terminal(s, pf, z, changed):
    local = slots(changed)
    check({x for x in s.path[z] if x in EDGES} == local, f"path to {z}")
    height = len(changed)
    check(z in s.scan[height], "terminal is a scanned exit")
    u = frozenset(local | {"xi", "tau", "q"})
    visible = {x for x in u if s.rep[x] and s.levels[x] == height and pf(u - {x})}
    check(visible == {z}, f"realized visible cofactor of {z}")


def verify_order(s, pf, route):
    """Verify two chains. Only in the 'close' case is the second chain
    hypothetical, with the closed fifth step temporarily restored.
    """
    first_sources, next_sources = ("s0", "sg"), ("s5", "si")
    if route == "close":
        exits = ["z1", "z2", "z3", "D0", "xi"]
        first = [("p", "W0"), ("r2", "V1"), ("r3", "U1"), ("r4", "D0")]
        second = [("L0", "N0"), ("G0", "X0"), ("xi", "Y0"), ("Z1", "Z0")]
        height, candidate = 4, CLOSED
    elif route == "through":
        # Take the private row r5 in place of U0 against D0. The fourth
        # exit is now intermediate, so realization uses its zero copy.
        exits = ["z1", "z2", "z3", "z4", "xi"]
        first_sources, next_sources = ("s0", "s5"), ("sg", "si")
        first = [("p", "L0"), ("r2", "G0"), ("r3", "xi"), ("r4", "z4")]
        second = [("W0", "N0"), ("V1", "X0"), ("U1", "Y0"), ("Z1", "Z0")]
        height, candidate = 5, set("XZVBFEL")
    else:
        check(route == "open", "known comparison route")
        exits = ["A1", "z2", "z3", "z4", "xi"]
        first = [("p", "W0"), ("X0", "V1"), ("Y0", "U1"), ("Z0", "Z1")]
        second = [("L0", "N0"), ("G0", "r2"), ("xi", "r3"), ("z4", "r4")]
        height, candidate = 1, OPEN

    steps = list(zip(["p", "r2", "r3", "r4", "r5"], exits))
    direct = [(a + "0", a + "1") for a in PAIRS if a + "0" not in s.shell]
    mate = {x: y for a, b in direct + steps for x, y in [(a, b), (b, a)]}
    links = {frozenset((steps[i][0], exits[i-1])) for i in range(1, 5)}
    # The table contains both copies of step four even when only one is used.
    links.add(frozenset(("r5", "D0")))
    links.add(frozenset(("r5", "z4")))
    levels = s.levels.copy()
    for j, (entrance, exit_) in enumerate(steps, 1):
        check(levels.setdefault(entrance, 8-j) == 8-j, "entrance level")
        check(levels.setdefault(exit_, j) == j, "exit level")

    # A physical slot used in a root rectangle must be on the retained
    # side of the parity split. Basic labels have bit one.
    for x, y in direct + steps:
        check(levels[x] + levels[y] == 8, "mate levels")
        for z in (x, y):
            if z in s.rep:
                check(all((levels[z] + int(i in TREE)) % 2 == 1 for i in s.rep[z]),
                      f"retained parity at {z}")

    def entry(x, y):
        if x not in s.rep or y not in s.rep:
            return int(frozenset((x, y)) in links)
        return int(levels[x] + levels[y] == LENGTH and y not in s.block[x] and s.k[x, y])

    def residual(a, b, x, y):
        # Schur complement of the 2 by 2 block on rows a, columns b.
        (aa, ab), (ba, bb) = [[entry(u, v) for v in b] for u in a]
        check((aa*bb ^ ab*ba) == 1, "invertible pivot")
        inverse = [[bb, ab], [ba, aa]]
        correction = sum(entry(x, b[j])*inverse[j][k]*entry(a[k], y)
                         for j in range(2) for k in range(2)) % 2
        return entry(x, y) ^ correction

    identity = [[1, 0], [0, 1]]
    a, c = first_sources, next_sources
    for i, (b, d) in enumerate(zip(first, second)):
        check(all(levels[x] == i for x in a+c), "row level")
        check(all(levels[y] == 7-i for y in b+d), "column level")
        check(len(set(b+d)) == len(set(a+c)) == 4, "distinct rows and columns")
        pivot = [[1, 0], [1, 1]] if route == "through" and i == 0 else identity
        check([[entry(x, y) for y in b] for x in a] == pivot, f"first pivot {i}")
        check([[residual(a, b, x, y) for y in d] for x in c] == identity, f"residual {i}")
        if route == "through" and i == 3:
            check([[entry(x, y) for y in ("r4", "D0")] for x in a] == identity,
                  "same initial central query with the private row")
        if route == "close" and i == 3:
            # At height four only direct records remain. Test *every*
            # remaining central record on all remaining level-three rows.
            central = [(u, v) for u, v in direct if levels[u] == levels[v] == 4]
            active = [z for pair in direct for z in pair if levels[z] == 3 and z not in a]
            check([u[:-1] for u, v in central] == ["Z"] + [f"P{j}" for j in range(5, 41)],
                  "all remaining central records")
            check(active == ["Y1"], "only one direct level-three row remains")
            for u, v in central:
                check(all(residual(a, b, x, v) == 0 for x in active), f"dead column {v}")
            check(entry("r5", "Z1") == 0 and residual(a, b, "r5", "Z1") == 1,
                  "hypothetical fifth step supplies the missing row")
        a, c = tuple(map(mate.get, b)), tuple(map(mate.get, d))
    check(a == first[-1][::-1] and c == second[-1][::-1], "central records")

    for gain, count, expected, used in [
        (1, height, candidate, set(first_sources)),
        (2, 5, WIN, set(first_sources + next_sources)),
    ]:
        positions = {x for pair in (first if gain == 1 else first + second) for x in pair}
        outside = {x[:-1] for x, y in direct if {x, y} & positions}
        check([q for q in steps if set(q) & positions] == steps[:count], "shell prefix")
        terminal = exits[count-1]
        local = {x[:-1] for x in s.path[terminal] if x in EDGES}
        change = outside | local
        check(len(change) == gain * LENGTH and len(used) == gain * 2, "tightness counts")
        check(START ^ change == expected, "decoded mask on the core")
        augmented = slots(change) | used
        check(pf(frozenset(augmented | {"xi", "tau", "p", "q"})) == 1, "exchange Pfaffian")
        new_tree = TREE ^ augmented
        check(len(new_tree) == len(VERTICES) and forest(new_tree), "decoded tree")

    if route == "close":
        check(height >= 4 and len(CLOSED ^ WIN) == 7, "closure and subsequent gain")
        print("With U0 we reach 47 pairs at height 4. All 37 remaining central pairs fail.")
        print("A fresh length-seven gain reaches 48. Restoring step five also gives a chain.")
    elif route == "through":
        check(len(candidate ^ WIN) == 7, "gain using direct records after closure")
        print("With r5 we reach 47 pairs at height 5. Direct records reach 48 in this table.")
    else:
        check(height < 4 and "xi" not in s.cuts[0][1], "fifth exit permitted under T")
        print("With Z first and terminal A1 we reach 47 pairs at height 1. A second gain reaches 48.")


def check_restart():
    """Probe the decoded forest using its surviving completion edges.

    Dates one, three and five give a new frozen table. First verify an
    extension there, then perform the fourth search round as a hit test.
    """
    tree = TREE ^ (slots(START ^ CLOSED) | {"s0", "sg"})
    check(forest(tree) and len(tree) == 99, "completion before restarting")
    fresh = Search(tree)
    fresh.grow(0, [("s5", "L0"), ("s5", "Rg0"), ("s5", "Ri0"), ("si", "N0")])
    check(not fresh.eligible(1), "shorter length one")
    fresh.grow(1, [("L1", "G0"), ("Rg1", "P10"), ("Rg1", "P20"),
                   ("Ri1", "P30"), ("Ri1", "P40"), ("N1", "X0")])
    check(not fresh.eligible(3), "shorter length three")
    fresh.grow(2, [("G1", "F0"), ("X1", "Y0")])
    check(not fresh.eligible(5), "shorter length five")
    check("Z" not in fresh.seen, "fresh central record")
    panels = [(("s5", "si"), ("L0", "N0")), (("L1", "N1"), ("G0", "X0")),
              (("G1", "X1"), ("F0", "Y0")), (("F1", "Y1"), ("Z1", "Z0"))]
    for i, (rows, columns) in enumerate(panels):
        check(all(fresh.level(x) == i for x in rows), "fresh row level")
        check(all(fresh.level(x) == 7-i for x in columns), "fresh column level")
        check([[fresh.k[x, y] for y in columns] for x in rows] == [[1, 0], [0, 1]],
              f"fresh pivot {i}")
    fresh.grow(3, [("F1", "Z1"), ("F1", "U0")])
    check(fresh.eligible(7) == [("Z0", "Y1")], "unique length-seven contact")
    left, right = fresh.path["Z0"], fresh.path["Y1"]
    check(left == "s5 L0 L1 G0 G1 F0 F1 Z1 Z0".split(), "left arm")
    check(right == "si N0 N1 X0 X1 Y0 Y1".split(), "right arm")
    check(set(left + right) == slots(CLOSED ^ WIN) | {"s5", "si"}, "seven flips")
    final = tree ^ set(left + right)
    check(len(final) == 99 and forest(final), "exchange at the fresh hit")
    print("In the fresh test the first hit is Z0 against Y1 at length seven.")


def emit_input(names):
    indices = {x: i for i, x in enumerate(names)}
    check(set(names) == VERTICES, "numeric encoding of vertices")
    print(len(names), *(indices[v] for pair in PAIRS.values() for edge in pair for v in edge))


def main():
    flags = argparse.ArgumentParser(description=__doc__)
    group = flags.add_mutually_exclusive_group()
    group.add_argument("--input", action="store_true", help="print only the numerical input")
    group.add_argument("--ordered-input", action="store_true",
                       help="use a numbering giving the displayed maximum-index roots")
    args = flags.parse_args()
    if args.input or args.ordered_input:
        emit_input(PRESCRIBED if args.ordered_input else NUMERIC)
        return
    input_checks()
    optimum_checks()
    s = Search()
    s.freeze()
    pf = pfaffian(s.k)
    for z, q in [("A1", "A"), ("D0", "BCDE"), ("xi", "BCDEF")]:
        check_terminal(s, pf, z, q)
    verify_order(s, pf, "close")
    check_restart()
    verify_order(s, pf, "open")
    verify_order(s, pf, "through")


if __name__ == "__main__":
    main()
