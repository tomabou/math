"""Check the fixed two-extension example in docs/TwoUpdates.md.

Run with Python 3.9 or newer. This uses exhaustive small-matrix tests,
including an independent computation by Pfaffian expansion. It checks
specified choices allowed by the paper. It does not simulate the tie
breaking or search for pivots in the formal solver.
"""

from functools import lru_cache
from itertools import combinations


VERTICES = "012345678abcdefghij"
PAIRS = {
    "C": ("01", "02"), "D": ("03", "04"), "G": ("07", "06"),
    "X": ("0a", "0b"), "Z": ("0c", "0d"), "V": ("0e", "0f"),
    "A": ("65", "1a"), "B": ("65", "02"), "F": ("05", "03"),
    "E": ("04", "01"), "L": ("58", "07"), "Y": ("0b", "0c"),
    "U": ("0d", "0e"), "W": ("gh", "0f"), "N": ("ij", "0a"),
}
EDGES = {p + str(i): e for p, pair in PAIRS.items() for i, e in enumerate(pair)}
SOURCES = {"s" + v: "o" + v for v in "058ghij"}
ENDPOINTS = EDGES | SOURCES
INITIAL = set("CDGXZV")
LENGTH = 7


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def slots(pairs):
    return {p + i for p in pairs for i in "01"}


def xor(terms):
    result = set()
    for term in terms:
        result.symmetric_difference_update(term)
    return result


def forest(names):
    """Independence by elimination on binary incidence columns."""
    pivots = {}
    vertices = VERTICES + "o"
    for x in names:
        u, v = ENDPOINTS[x]
        w = (1 << vertices.index(u)) ^ (1 << vertices.index(v))
        while w:
            j = w.bit_length()
            if j not in pivots:
                pivots[j] = w
                break
            w ^= pivots[j]
        else:
            return False
    return True


BASIS = slots(INITIAL) | SOURCES.keys()


def initial_table():
    check(len(set(VERTICES)) == len(BASIS) == 19 and forest(BASIS), "initial tree")
    distances = []
    total = 0
    for q in combinations(PAIRS, 7):
        total += 1
        if forest(slots(q)):
            distances.append(len(INITIAL ^ set(q)))
    check((total, len(distances), min(distances)) == (6435, 29, 7), "target length")

    # Six copies put length seven in J3. Clear denominators and powers.
    n = 6 * len(VERTICES)
    check(n == 114 and n**3 < LENGTH**13 and LENGTH**2000 <= n**999, "J3 range")
    check(n // LENGTH**2 == 2 and 2**160 * LENGTH**64 <= n**63, "J3 cap")
    print("Seven-pair forests: 29 of 6435, minimum distance 7. Six-copy cap: 2.")

    k = {(x, y): 0 for x in ENDPOINTS for y in ENDPOINTS}
    for y in ENDPOINTS.keys() - BASIS:
        for x in BASIS:
            k[x, y] = k[y, x] = int(forest((BASIS - {x}) | {y}))
    return k


class Search:
    """Replay the three rounds for this instance with the indicated orders.

    Both insertions are fresh and the common block is a single source.
    The checks below enforce these simplifications on the supplied graph.
    """

    def __init__(self, k0):
        self.k0 = k0
        self.k = k0.copy()
        self.rep = {x: (x,) for x in ENDPOINTS}
        self.block = {x: slots(x[0]) if x in EDGES else {x} for x in ENDPOINTS}
        self.path = {x: [x] for x in SOURCES}
        self.pred = {}
        self.unseen = set(PAIRS)
        self.scan = [list(SOURCES)] + [[] for _ in range(LENGTH)]
        self.cuts = []
        self.retired = set()
        self.aux = set()

    def level(self, x):
        if x in self.path:
            return sum(u in EDGES for u in self.path[x]) // 2
        if x in self.pred:
            return LENGTH - self.level(self.pred[x])
        check(x in EDGES and x[0] in self.unseen, f"missing level at {x}")
        return (LENGTH + 1) // 2

    def grow(self, i, discoveries):
        found = []
        for c in self.scan[i]:
            for pair in PAIRS:
                if pair not in self.unseen:
                    continue
                contacts = [x for x in slots(pair) if self.k[c, x]]
                if not contacts:
                    continue
                check(len(contacts) == 1, f"immediate insertion at {pair}")
                g, = contacts
                mate, = slots(pair) - {g}
                self.unseen.remove(pair)
                self.pred[g] = self.pred[mate] = c
                self.path[mate] = self.path[c] + [g, mate]
                self.scan[i + 1].append(mate)
                found.append((c, g))
        check(found == discoveries, f"Grow {i}: {found}")

    def joins(self, date):
        return [(x, y) for h in range(date // 2 + 1, date + 1)
                for x in self.scan[h] for y in self.scan[date - h]
                if y not in self.block[x] and self.k[x, y]]

    def insert(self, date, x, y, g, h, bud, tip):
        check(self.joins(date) == [(x, y)], f"Join at date {date}")
        c = self.path[x][0]
        left, right = self.path[x][1:], self.path[y][1:]
        check(c == self.path[y][0] == "s0" and (left[0], right[0]) == (g, h), "arms")
        a = set().union(*(self.block[z] for z in left))
        b = set().union(*(self.block[z] for z in right))
        check(a.isdisjoint(b), "common block")
        region = a | b
        old = set(self.rep)
        l = {z for z in old - region if self.k[z, g]}
        d = {z for z in region if self.k[z, c]}
        check(d == {g, h}, "two heads")
        for u in l:
            for v in d:
                self.k[u, v] ^= 1
                self.k[v, u] ^= 1
        for z in old | {bud, tip}:
            self.k[bud, z] = self.k[z, bud] = int(z in l)
            self.k[tip, z] = self.k[z, tip] = int(z in d)
        self.k[bud, tip] = self.k[tip, bud] = 1

        check(len(self.rep[g]) == len(self.rep[h]) == 1, "head representatives")
        self.rep[bud] = self.rep[g]
        self.rep[h] += self.rep[g]
        self.rep[g] = self.rep[tip] = ()
        self.aux.update((bud, tip))
        self.retired.add(g)
        merged = region | {bud, tip}
        self.cuts.append((date, merged - {bud}))
        for z in merged:
            self.block[z] = merged
        for z, path in self.path.items():
            if region.intersection(path):
                check(path[0] == c, f"splice at {z}")
                path[1:1] = [bud, tip]
        self.path[tip] = [c, bud, tip]
        self.pred[bud] = c
        for z in region:
            if self.pred.get(z) == c:
                self.pred[z] = tip

        # Here no two pending, nonretiring positions share an insertion level.
        added = set()
        for end, other in [(x, y), (y, x)]:
            arm = self.path[end]
            for j in range(3, len(arm)):
                z = arm[j]
                if z in self.path:
                    continue
                self.path[z] = self.path[other] + arm[j + 1:][::-1] + [z]
                level = self.level(z)
                check(level == date - self.level(self.pred[z]), f"label at {z}")
                if z != g:
                    check(level not in added, "tied new labels")
                    self.scan[level].append(z)
                    added.add(level)
        check(not self.joins(date), f"remaining Join at date {date}")
        for u in self.rep:
            for v in self.rep:
                if v not in self.block[u]:
                    value = sum(self.k0[i, j] for i in self.rep[u] for j in self.rep[v])
                    check(self.k[u, v] == value % 2, f"external entry {u},{v}")

    def freeze(self):
        self.grow(0, [("s0", "A0"), ("s0", "B0"), ("s0", "F0"),
                      ("s5", "L0"), ("sg", "W0"), ("si", "N0")])
        check(self.scan[1] == "A1 B1 F1 L1 W1 N1".split(), "level one")
        check(not self.joins(1), "first Join")
        self.grow(1, [("A1", "C0"), ("A1", "X0"), ("F1", "D0"),
                      ("L1", "G0"), ("W1", "V1")])
        self.insert(3, "C1", "B1", "A0", "B0", "xi", "tau")
        check(self.rep["xi"] == ("A0",), "first bud")
        check(self.path["C0"] == "s0 xi tau B0 B1 C1 C0".split(), "path to C0")
        check(self.scan[2] == "C1 X1 D1 G1 V0 C0".split(), "level two")
        self.grow(2, [("X1", "Y0"), ("D1", "E0"), ("V0", "U1")])
        self.insert(5, "E1", "C0", "F0", "xi", "p", "q")
        check(self.path["A1"] == "s0 p q xi tau A0 A1".split(), "path to A1")
        check(self.path["xi"] == "s0 p q F0 F1 D0 D1 E0 E1 C0 C1 B1 B0 tau xi".split(),
              "path to xi")
        inner, outer = self.cuts[0][1], self.cuts[1][1]
        check(inner == slots("ABC") | {"tau"}, "inner shell")
        check(outer == slots("ABCDEF") | {"xi", "tau", "q"}, "outer shell")
        check(self.level("q") == self.level("tau") == 0, "tip levels")
        check(self.level("A1") == 1 < 4 <= self.level("xi") == 5, "rule T")
        check("xi" in outer - inner and "xi" in self.scan[5], "permitted extension")
        for path in self.path.values():
            check(len(path) == len(set(path)), f"repetition in {path}")
            check(all(self.k[x, y] for x, y in zip(path[::2], path[1::2])), "path contact")
        for (x, y), bit in self.k.items():
            if bit:
                price = next((d for d, cut in self.cuts if {x, y} <= cut), LENGTH)
                check(self.level(x) + self.level(y) >= price, f"pricing {x},{y}")
        print("Fresh insertions at dates 3 and 5. Terminal levels: 1 and 5.")
        return outer


def paths_of_units(s):
    """Recover each original unit by following the difference labels."""
    loc = {rep[0]: x for x, rep in s.rep.items() if rep}
    check(len(loc) == sum(bool(r) for r in s.rep.values()) == len(ENDPOINTS), "labels")
    paths = {}
    for name in ENDPOINTS:
        path, i = [], name
        while True:
            z = loc[i]
            check(z not in path, "label cycle")
            path.append(z)
            if len(s.rep[z]) == 1:
                break
            i = s.rep[z][1]
        check(xor(s.rep[z] for z in path) == {name}, f"unit {name}")
        check(set(path) <= {name} | s.aux, "support of D")
        paths[name] = path
    check(paths["A0"] == ["xi", "p"] and paths["F0"] == ["p"], "unit paths")
    check(paths["B0"] == ["B0", "xi", "p"], "difference path")
    return paths


def pfaffian(matrix):
    """Expand at the first remaining index. Signs disappear in GF(2)."""
    @lru_cache(None)
    def pf(indices):
        if not indices:
            return 1
        x = min(indices)
        return sum(pf(indices - {x, y}) for y in indices - {x} if matrix[x, y]) % 2

    return pf


def check_cofactors(s, outer, pf):
    paths = paths_of_units(s)
    border = s.k0.copy()
    for x in ENDPOINTS:
        border["*", x] = border[x, "*"] = int(bool(set(paths[x]) - outer))
    bordered_pf = pfaffian(border)
    result = {}
    for height in range(7):
        for q in combinations("ABCDEF", height):
            a = frozenset(slots(q))
            indices = a | (s.aux & outer)
            w = {x for x in indices if pf(indices - {x})}
            for x in indices:
                check(sum(s.k[x, z] for z in w) % 2 == 0, f"kernel at {x}")
            beta = {x for x in a if bordered_pf((a | {"*"}) - {x})}
            check(beta == w & a == xor(s.rep[z] for z in w), f"bordered system {q}")
            projected = {x for x in w if s.level(x) == height}
            r = xor(s.rep[z] for z in projected)
            decoded = xor(s.rep[z] for i in beta for z in paths[i]
                          if z in outer and s.level(z) == height)
            check(decoded == r and len(r) <= 2 and r <= slots("ABCDEF"), f"exit {q}")
            result[frozenset(q)] = (w, projected, r)
    check(len(result) == 64, "subsets")
    check(result[frozenset("A")] == ({"A1"}, {"A1"}, {"A1"}), "height 1")
    w, projected, r = result[frozenset("BCDEF")]
    check(w == {"B0", "F0", "xi"} and projected == {"F0", "xi"}, "cofactor")
    check({z for z in w if s.k["tau", z]} == {"B0", "xi"}, "inner tip equation")
    check({z for z in w if s.k["q", z]} == {"F0", "xi"}, "outer tip equation")
    check(all(set(s.rep[z]).isdisjoint(BASIS) for z in w), "nontree support")
    check(s.level("B0") == 3 and s.retired == {"A0", "F0"}, "retired positions")
    check(r == set(s.rep["xi"]) == {"A0", "F0"}, "height 5")
    check(s.k0["G1", "A0"] == s.k["G1", "xi"] == 1 and not s.k0["G1", "F0"],
          "external read")
    print("All 64 cofactor tests passed. Height 5 uses A0 and F0, only A0 reads G1.")


def check_extensions(s, outer, pf):
    # The two columns of each minor become rows through their record mates
    # except for the last two columns, which form a single central record.
    steps = [("p", "A1"), ("r2", "z2"), ("r3", "z3"), ("r4", "z4"), ("r5", "xi")]
    price = {x: s.level(x) for x in s.rep}
    for j, (entrance, exit_) in enumerate(steps, start=1):
        check(price.setdefault(entrance, 8 - j) == 8 - j, "entrance level")
        check(price.setdefault(exit_, j) == j, "exit level")
    private = {frozenset((pair[0], prev[1])) for pair, prev in zip(steps[1:], steps)}
    check(private == {frozenset(p) for p in [("r2", "A1"), ("r3", "z2"),
                                             ("r4", "z3"), ("r5", "z4")]}, "links")
    records = [tuple(p + i for i in "01") for p in PAIRS if p + "0" not in outer] + steps
    mate = {x: y for a, b in records for x, y in ((a, b), (b, a))}

    def entry(x, y, trim=False):
        if x not in s.rep or y not in s.rep:
            return int(frozenset((x, y)) in private)
        if price[x] + price[y] != LENGTH or y in s.block[x]:
            return 0
        if trim and "xi" in (x, y):
            # Intentionally erroneous truncation to V({B,C,D,E,F}).
            other = y if x == "xi" else x
            return sum(s.k0[i, j] for i in set(s.rep["xi"]) & slots("BCDEF")
                       for j in s.rep[other]) % 2
        return s.k[x, y]

    def block(rows, cols, trim=False):
        return [[entry(x, y, trim) for y in cols] for x in rows]

    def residual(a, b, c, d, trim=False):
        # D + C A^{-1} B, where the first pivot A is the identity.
        check(block(a, b, trim) == identity, "first pivot")
        return [[entry(x, y, trim) ^
                 (entry(x, b[0], trim) & entry(a[0], y, trim)) ^
                 (entry(x, b[1], trim) & entry(a[1], y, trim))
                 for y in d] for x in c]

    identity = [[1, 0], [0, 1]]
    cols1 = [("p", "W0"), ("X0", "V1"), ("Y0", "U1"), ("Z0", "Z1")]
    cols2 = [("L0", "N0"), ("G0", "r2"), ("xi", "r3"), ("z4", "r4")]
    a, c = ("s0", "sg"), ("s5", "si")
    consumed = set(a) | set(c)
    check(len(consumed) == 4 and consumed <= SOURCES.keys(), "distinct sources")
    for level, (b, d) in enumerate(zip(cols1, cols2)):
        check(all(price[x] == level for x in a + c), "row level")
        check(all(price[y] == 7 - level for y in b + d), "column level")
        check(len(set(b + d)) == 4, "distinct columns")
        expected = [[1, 0], [0, 0]] if level == 1 else identity
        check(block(c, d) == expected, f"raw block {level}")
        check(residual(a, b, c, d) == identity, f"residual block {level}")
        if level == 1:
            check(entry("N1", "X0") == entry("A1", "r2") == 1, "Schur correction")
        if level == 2:
            check(residual(a, b, c, d, trim=True) == [[0, 0], [0, 1]], "truncation")
        a, c = tuple(map(mate.get, b)), tuple(map(mate.get, d))
    check(a == cols1[-1][::-1] and c == cols2[-1][::-1], "central pairs")
    print("All 8 pivot tests passed. Truncation gives rank 1 at level 2.")

    for day, (used, terminal, count, expected) in enumerate([
        ({"s0", "sg"}, "A1", 1, "CDGAYUW"),
        (consumed, "xi", 5, "BFELYUWN"),
    ], start=1):
        columns = {x for pair in (cols1 if day == 1 else cols1 + cols2) for x in pair}
        taken = [record for record in records if columns.intersection(record)]
        check(len(taken) == day * LENGTH, "record count")
        check([r for r in taken if r in steps] == steps[:count], "shell prefix")
        direct = {x[0] for x, y in taken if (x, y) not in steps}
        local = {x[0] for x in s.path[terminal] if x in EDGES}
        check(local == set("A" if day == 1 else "BCDEF"), "terminal path")
        changed = slots(local | direct) | used
        check(len(local | direct) == day * LENGTH and len(used) == 2 * day, "tightness")
        check(pf(frozenset(changed | s.aux)) == 1, "augmented Pfaffian")
        new = INITIAL ^ (local | direct)
        check(new == set(expected) and len(new) == 6 + day, "decoded set")
        check(len(BASIS ^ changed) == 19, "tree size")
        check(forest(slots(new)) and forest(BASIS ^ changed), "decoded forest and tree")
        print(f"Success {day}: {expected} is a forest of {len(new)} pairs.")

    # A feasible set larger than eight would have several feasible eight-subsets.
    forests = [set(q) for q in combinations(PAIRS, 8) if forest(slots(q))]
    check(forests == [new], "unique optimum")
    print("The second selection is the unique maximum on these 19 vertices.")


if __name__ == "__main__":
    search = Search(initial_table())
    shell = search.freeze()
    frozen_pf = pfaffian(search.k)
    check_cofactors(search, shell, frozen_pf)
    check_extensions(search, shell, frozen_pf)
