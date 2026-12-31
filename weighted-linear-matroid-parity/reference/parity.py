"""Readable exact finite-field implementation of the paper's local search.

Use solve(matrix, costs, prime) for a small matrix over a prime field.
The implementation favors inspection. It uses ordinary dense updates,
unbounded integers for labels, and linear scans for contact discovery.
It is independent of the verified instruction-count programs.
"""

from __future__ import annotations
from collections import Counter
from dataclasses import dataclass
from typing import Iterator


def reverse(legs):
    return [(node, y, x) for node, x, y in reversed(legs)]


@dataclass(eq=False)
class Line:
    number: int

    @property
    def sites(self):
        return (2 * self.number, 2 * self.number + 1)

    @property
    def block(self):
        return set(self.sites)

    def exits(self, start):
        assert start in self.sites
        return (start ^ 1,)


class Ring:
    def __init__(self, tip, bud, blocked, chain, fork=None):
        self.q = 0
        self.set_shape(tip, bud, blocked, chain, fork)

    def set_shape(self, tip, bud, blocked, chain, fork):
        self.tip, self.bud, self.blocked = tip, bud, blocked
        self.chain, self.fork = chain, fork
        self.children = [leg[0] for leg in chain]
        if fork:
            self.children.insert(0, fork[0])
        assert chain and len(set(self.children)) == len(self.children)
        assert len(self.children) > 1 or isinstance(self.children[0], Line)
        self.inside = {tip}
        offered = []
        for child in self.children:
            self.inside.update(child.block)
            offered.extend(child.sites)
        assert blocked in offered
        offered.remove(blocked)
        self.ports = tuple(offered)
        self.sites = (bud,) + self.ports
        self.block = self.inside | {bud}
        self.owner = {s: child for child in self.children for s in child.sites}

    def exits(self, start):
        assert start in self.sites
        return self.ports if start == self.bud else (self.bud,)

    def route(self, x):
        """The directed legs from the tip to port x, as in Section 4."""
        assert x in self.ports
        if self.fork:
            unit, a, b = self.fork
            if self.owner[x] == unit:
                return [(unit, unit.bud, x)]
        for direction in (0, 1):
            legs = []
            if self.fork:
                legs.append((unit, unit.bud, b if direction else a))
            for child, u, v in reverse(self.chain) if direction else self.chain:
                if self.owner[x] == child:
                    if x in child.exits(u):
                        return legs + [(child, u, x)]
                    break
                legs.append((child, u, v))
        raise AssertionError("port without a route")


class Search:
    """Inspect events, matrix M, prices price and the tree top while executing."""

    def __init__(self, matrix, costs, prime, *, audit=True, trace=False):
        self.m, self.n = len(matrix), 2 * len(costs)
        if prime < 2:
            raise ValueError("the modulus must be prime")
        self.field = prime
        self.A = [list(row) for row in matrix]
        self.costs = list(costs)
        if not all(isinstance(w, int) for w in self.costs):
            raise TypeError("costs must be integers")
        assert self.m > 0 and self.m % 2 == 0 and self.m <= self.n
        assert all(len(r) == self.n for r in self.A)
        self.audit, self.trace = audit, trace
        self.events, self.history = Counter(), []
        self.clock, self.price, self.side, self.M = 0, {}, {}, {}
        self.next = 0
        penalty = 1 + 2 * sum(abs(c) for c in self.costs)
        padded = self.costs + [penalty] * (self.m // 2)
        self.num = len(padded)
        self.lines = [Line(i) for i in range(self.num)]
        self.top = self.lines[:]
        self.roots = []
        # Doubling makes half-prices integral. The primary digit dominates
        # every lower digit on these instances. The secondary radix is 32.
        self.scale = 32 ** (self.num + self.m + 3) * (self.num + 2) ** 6
        self.root_primary = 1 + sum(abs(c) for c in padded)
        self.labels = [2 * (w * self.scale + 32**i) for i, w in enumerate(padded)]
        for c in self.labels:
            self.new(c // 2, 1)
            self.new(c // 2, 1)
        for i, row in enumerate(self.A):
            r = self.new(2 * (self.root_primary * self.scale + 32 ** (i + self.num)), 0)
            self.roots.append(r)
            for j, x in enumerate(row):
                self.set(r, j, x)
            self.set(r, self.n + i, 1)
        self.root_labels = {r: self.price[r] for r in self.roots}
        self.parent = {}

    def record(self, what):
        self.events[what] += 1
        if self.trace:
            tw = (self.clock + self.scale // 2) // self.scale - 2 * self.root_primary
            self.history.append((what, tw, tuple(self.selected())))

    def selected(self):
        return [e.number for e in self.lines if not self.side[2 * e.number]]

    def new(self, price, side):
        k = self.next
        self.next += 1
        self.price[k] = price
        self.side[k] = side
        self.M[k] = {}
        return k

    def get(self, i, j):
        return self.M[i].get(j, 0)

    def set(self, i, j, v):
        v %= self.field
        if v:
            assert i != j and self.side[i] != self.side[j], (i, j, v)
            self.M[i][j] = v
            self.M[j][i] = (-v) % self.field
        else:
            self.M[i].pop(j, None)
            self.M[j].pop(i, None)

    def erase(self, i):
        for j in list(self.M[i]):
            self.set(i, j, 0)
        del self.M[i], self.price[i], self.side[i]

    def clear(self, i, y, donor):
        """Remove M[i,y] by adding the dummy donor to y on both axes."""
        if not self.get(i, y):
            return
        assert donor != y and self.side[donor] == self.side[y]
        a = -self.get(i, y) * pow(self.get(i, donor), -1, self.field)
        for j, v in self.M[donor].items():
            self.set(j, y, self.get(j, y) - a * v)
        assert not self.get(i, y)

    def pivot(self, a, b, delete=False):
        """Apply the two-site principal pivot, or eliminate a pair at release."""
        m = self.get(a, b)
        assert m and self.price[a] + self.price[b] == 0
        inv = pow(m, -1, self.field)
        A, B = dict(self.M[a]), dict(self.M[b])
        del A[b], B[a]
        for i, u in A.items():
            for j, v in B.items():
                self.set(i, j, self.get(i, j) - u * v * inv)
        if delete:
            self.erase(a)
            self.erase(b)
            return
        for i in A:
            self.set(a, i, 0)
        for i in B:
            self.set(b, i, 0)
        for i in (a, b):
            self.side[i] ^= 1
            self.price[i] *= -1
        self.set(a, b, -inv)
        for i, u in A.items():
            self.set(b, i, -u * inv)
        for i, v in B.items():
            self.set(a, i, v * inv)

    def rings(self, units=None) -> Iterator[Ring]:
        for node in self.top if units is None else units:
            if isinstance(node, Ring):
                yield node
                yield from self.rings(node.children)

    def refresh(self):
        self.owner = {s: u for u in self.top for s in u.sites}
        self.owner.update({s: s for s in self.roots})
        self.h = self.price.copy()
        for u in self.rings():
            for i in u.inside:
                self.h[i] -= u.q
        self.send = list(self.roots)
        self.idle = []
        for u in self.top:
            if u in self.parent:
                self.send.extend(u.exits(self.parent[u][1]))
            else:
                self.idle.extend(u.sites)
        self.send.sort()
        self.idle.sort()
        if self.audit:
            self.check()

    def path(self, s):
        route = []
        while s not in self.roots:
            u = self.owner[s]
            r, g = self.parent[u]
            route.append((u, g, s))
            s = r
        return s, list(reversed(route))

    def check(self):
        """Direct checks of the physical matrix, visible forest and nested shields."""
        rings = list(self.rings())
        assert len(set(self.h[s] for s in self.send)) == len(self.send)
        assert set(self.parent) <= set(self.top)
        assert sum(len(u.block) for u in self.top) + len(self.roots) == len(self.M)
        for r in self.roots:
            assert self.price[r] + self.clock == self.root_labels[r]
        for u in self.lines:
            a, b = u.sites
            assert self.side[a] == self.side[b]
            assert (
                self.price[a] + self.price[b]
                == (2 * self.side[a] - 1) * self.labels[u.number]
            )
        for u, (r, g) in self.parent.items():
            assert r in self.send and self.owner[r] != u and self.owner[g] == u
            assert self.get(r, g) and self.h[r] + self.h[g] == 0
        for i, row in self.M.items():
            for j, v in row.items():
                assert (
                    self.side[i] != self.side[j]
                    and (self.get(j, i) + v) % self.field == 0
                )
                if i < j:
                    distance = sum(
                        u.q for u in rings if (i in u.inside) != (j in u.inside)
                    )
                    assert self.price[i] + self.price[j] >= distance, ("slack", i, j)
        for u in rings:
            t, d = u.tip, u.bud
            assert self.price[t] + self.price[d] == u.q and u.q >= 0
            assert set(self.M[t]) - u.inside == {d}
            assert set(self.M[d]) & u.inside == {t}
            assert not set(self.M[u.blocked]) - u.inside
            assert len({self.h[y] for y in u.ports}) == len(u.ports)
            through = u.chain
            if u.fork:
                child, a, b = u.fork
                assert (
                    u.blocked == child.bud
                    and a != b
                    and a in child.ports
                    and b in child.ports
                )
                links = [(t, child.bud), (a, through[0][1]), (through[-1][2], b)]
            else:
                assert u.blocked in (through[0][1], through[-1][2])
                links = [(t, through[0][1]), (t, through[-1][2])]
            links += [(x[2], y[1]) for x, y in zip(through, through[1:])]
            for child, a, b in through:
                assert b in child.exits(a)
            for i, j in links:
                assert self.get(i, j) and self.h[i] + self.h[j] == 2 * (
                    self.h[t] - self.price[t]
                ), (i, j, t)

    def contacts(self):
        for k, i in enumerate(self.send):
            for j in self.send[k + 1 :]:
                if self.owner[i] != self.owner[j] and self.get(i, j):
                    yield self.h[i] + self.h[j], "meet", i, j
        for j in self.idle:
            for i in self.send:
                if self.get(i, j):
                    yield 2 * (self.h[i] + self.h[j]), "grow", i, j

    def sweep(self):
        """Clear forward parent-to-port entries in increasing forest depth."""
        by_depth = sorted(
            self.parent, key=lambda u: len(self.path(self.parent[u][0])[1])
        )
        for u in by_depth:
            r, g = self.parent[u]
            if isinstance(u, Ring) and g == u.bud:
                for y in u.ports:
                    if self.get(r, y):
                        assert self.h[y] > self.h[g]
                        self.clear(r, y, g)
                        self.record("sweep")

    def tick(self):
        """Jump to the next positive event using doubled waiting times."""
        self.sweep()
        reverse_due = [
            (2 * u.q, u)
            for u, (r, g) in self.parent.items()
            if isinstance(u, Ring) and g != u.bud
        ]
        dt = min([w for w, _, _, _ in self.contacts()] + [w for w, _ in reverse_due])
        assert dt > 0 and dt % 2 == 0
        expire = [u for w, u in reverse_due if w == dt]
        assert len(expire) <= 1
        step = dt // 2
        self.clock += step
        for r in self.roots:
            self.price[r] -= step
        for u, (r, g) in self.parent.items():
            if isinstance(u, Line):
                self.price[g] += step
                self.price[g ^ 1] -= step
            else:
                delta = step if g == u.bud else -step
                self.price[u.bud] += delta
                u.q += delta
        self.record("tick")
        if expire:
            self.refresh()
            self.release(expire[0])

    def release(self, u):
        """Open a reverse ring. Repair a lost entry, or refold on a tied contact."""
        self.record("release")
        r, g = self.parent.pop(u)
        legs = reverse(u.route(g))
        a = legs[-1][2]
        assert u.q == 0
        self.pivot(u.tip, u.bud, delete=True)
        self.top.remove(u)
        self.top.extend(u.children)
        if not self.get(r, g):
            self.record("cancellation")
            legs = reverse(legs)
        prev = r
        for v, entry, nxt in legs:
            assert self.get(prev, entry)
            self.parent[v] = (prev, entry)
            prev = nxt
        for child, (s, entry) in list(self.parent.items()):
            if s == u.bud:
                assert self.get(prev, entry)
                self.parent[child] = (prev, entry)
        self.refresh()
        if self.get(r, g) and self.get(r, a) and self.h[r] + self.h[a] == 0:
            self.record("refold")
            self.fold(r, g, legs)

    def fold(self, r, g, chain, fork=None):
        """Border formula, including an already detected release tie."""
        t, d = self.new(self.h[r], self.side[r]), self.new(-self.h[r], self.side[g])
        u = Ring(t, d, g, chain, fork)
        scale = pow(self.get(r, g), -1, self.field)
        cols = {j: x * scale for j, x in self.M[r].items() if j in u.inside}
        rows = {i: -x for i, x in self.M[g].items() if i not in u.inside}
        for i, x in rows.items():
            self.set(i, d, x)
            for j, y in cols.items():
                self.set(i, j, self.get(i, j) - x * y)
        for j, y in cols.items():
            self.set(t, j, y)
        self.set(t, d, -1)
        for child in u.children:
            self.top.remove(child)
            del self.parent[child]
        self.top.append(u)
        self.parent[u] = (r, d)
        self.record("fork" if fork else ("unary" if len(chain) == 1 else "simple"))

    def collide(self, root, left, right):
        """Fold a same-tree collision or project a single composite leg."""
        r = root
        while left and right and left[0] == right[0]:
            _, _, r = left.pop(0)
            right.pop(0)
        if not left:
            left, right = right, left
        g = left[0][1]
        if right and left[0][0] == right[0][0]:
            fork = (left[0][0], left[0][2], right[0][2])
            self.fold(r, g, left[1:] + reverse(right[1:]), fork)
            return
        chain = left + reverse(right)
        if len(chain) == 1 and isinstance(chain[0][0], Ring):
            u, x, z = chain[0]
            y = z if x == u.bud else x
            self.clear(r, y, u.bud)
            if x != u.bud:
                for child, (s, entry) in list(self.parent.items()):
                    if s == u.bud:
                        self.parent[child] = (y, entry)
                self.parent[u] = (r, u.bud)
                self.record("turn")
            else:
                self.record("direct")
        else:
            self.fold(r, g, chain)

    def prepare_children(self, legs):
        """Prepare child interfaces, retaining actual names before and after pivots."""
        before, after, extra_tips, old_buds = {}, {}, {}, []
        for child, a, b in legs:
            if isinstance(child, Line):
                before[a] = after[a] = a
                before[b] = after[b] = b
                continue
            d = child.bud
            x = b if a == d else a
            z, other = self.prepare(child, x)
            before.update(other)
            after.update(other)
            before[d], before[x] = d, child.bud
            after[d], after[x] = z, child.bud
            extra_tips[child.bud] = child.tip
            old_buds.append(d)
        return before, after, extra_tips, old_buds

    def prepare(self, u, x):
        """Install a new tip and pre-pivot bud. Return the exterior row transfers."""
        route = u.route(x)
        old_ports, old_tip = u.ports, u.tip
        chain, fork = u.chain, u.fork
        if fork and len(route) > 1 and route[0][2] == fork[2]:
            fork = (fork[0], fork[2], fork[1])
            chain = reverse(chain)
        if not fork and route[0][1] != chain[0][1]:
            chain = reverse(chain)
        before, after, extra, retired = self.prepare_children(route)
        inside = {old_tip}.union(*(child.block for child in u.children))
        inside.update(retired)
        X = before[x]
        T = self.new(-self.price[X], 1 - self.side[X])
        D = self.new(self.price[X] - u.q, self.side[X])
        for i, v in self.M[X].items():
            if i not in inside:
                self.set(D, i, v)
        # Choosing M[T,X]=1 makes the new tip's exterior scale equal to one.
        self.set(T, X, 1)
        if X in extra:
            self.set(T, extra[X], 1)
        first = route[0][1]
        self.pivot(old_tip, before[first])
        swap = {}
        for (_, _, v), (_, w, _) in zip(route, route[1:]):
            self.pivot(before[v], before[w])
            swap[v], swap[w] = w, v
        self.pivot(X, T)
        for site in [old_tip] + retired:
            self.erase(site)

        def image(v):
            return after.get(v, v)

        def rename(legs):
            return [(child, image(a), image(b)) for child, a, b in legs]

        new_fork = None
        if not fork or len(route) > 1:
            used = len(route) - int(fork is not None)
            last, entry, normal = chain[used - 1]
            changed = x != normal
            middle = []
            if fork:
                child, a, b = fork
                middle = [(child, a, b)]
            if changed:
                new_fork = (last, image(entry), image(normal))
            new_chain = rename(
                reverse(chain[: used - int(changed)]) + middle + reverse(chain[used:])
            )
            if not fork and first in old_ports:
                swap[first] = chain[-1][2]
        else:
            child, a, b = fork
            if x in (a, b):
                if x == b:
                    a, b = b, a
                    chain = reverse(chain)
                new_chain = rename([(child, a, b)] + reverse(chain))
            else:
                new_fork = child, image(a), image(b)
                new_chain = chain
        others = {v: image(swap.get(v, v)) for v in old_ports if v != x}
        u.set_shape(T, D, image(x), new_chain, new_fork)
        z = image(first)
        assert set(others.values()) | {z} == set(u.ports) and z not in others.values()
        self.record("renew_" + ("F" if fork else "S") + ("F" if new_fork else "S"))
        return z, others

    def cleanup(self):
        """Restore the three matrix zero conditions after the top pivots."""
        rings = list(self.rings())
        for u in reversed(rings):
            for i in list(self.M[u.tip]):
                if i not in u.block:
                    self.clear(u.tip, i, u.bud)
        for u in rings:
            for i in list(self.M[u.bud]):
                if i in u.inside and i != u.tip:
                    self.clear(u.bud, i, u.tip)
        for u in reversed(rings):
            for i in list(self.M[u.blocked]):
                if i not in u.block:
                    self.clear(u.blocked, i, u.tip)

    def augment(self, r, left, s, right):
        """Resolve a collision of distinct trees. Begin the next phase."""
        before, _, _, old_buds = self.prepare_children(left + right)
        links = []
        for k, leg in [(r, left), (s, right)]:
            if leg:
                links.append((k, before[leg[0][1]]))
                links.extend((before[a[2]], before[b[1]]) for a, b in zip(leg, leg[1:]))
        links.append(
            (before[left[-1][2]] if left else r, before[right[-1][2]] if right else s)
        )
        # Any order of the unique matching is safe. If a pivot affected
        # another matched entry tightly, there would be a tight 4-cycle.
        for a, b in links:
            self.pivot(a, b)
        for i in [r, s] + old_buds:
            self.erase(i)
        self.roots.remove(r)
        self.roots.remove(s)
        self.cleanup()
        self.parent.clear()
        self.record("augment")
        if self.audit:
            self.refresh()
            assert all(u.q > 0 for u in self.rings())

    def run(self):
        while self.roots:
            self.refresh()
            for dt, kind, i, j in self.contacts():
                assert dt >= 0
                if dt == 0:
                    if kind == "grow":
                        u = self.owner[j]
                        self.parent[u] = (i, j)
                        self.record(
                            "grow"
                            if isinstance(u, Line)
                            else ("forward" if j == u.bud else "reverse")
                        )
                    else:
                        r, left = self.path(i)
                        s, right = self.path(j)
                        if r == s:
                            self.collide(r, left, right)
                        else:
                            self.augment(r, left, s, right)
                    break
            else:
                self.tick()
        result = self.selected()
        assert 2 * len(result) == self.m
        if any(i >= len(self.costs) for i in result):
            return None
        return result


def solve(matrix, costs, prime=3):
    """Return zero-based line indices or None. Field inputs are residues mod prime.

    The column count must be twice the cost count. Costs are signed integers.
    As in the paper, assume full row rank. The modulus must be prime.
    Use Python with assertions enabled for the internal consistency checks.
    """
    if not matrix:
        return []
    if len(matrix) % 2:
        return None
    return Search(matrix, costs, prime).run()


if __name__ == "__main__":
    example = [
        [1, 0, 1, 0, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0, 1, 0],
        [0, 0, 0, 1, 1, 0, 0, 0],
        [0, 0, 0, 0, 0, 1, 0, 1],
    ]
    engine = Search(example, [-5, -4, 4, 1], 3, trace=True)
    assert engine.run() == [1, 3]
    for kind, time, basis in engine.history:
        print(f"{kind:<12} time {time / 2:6g}   selected {basis}")
