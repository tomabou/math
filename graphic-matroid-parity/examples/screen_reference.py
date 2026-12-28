"""Reference for GMP.Screen.front on valid original endpoint arrays.

Read one graph per line. A line contains n followed by the four endpoints
of each pair. Output matches examples/Screen.lean --batch, including the
final assignment and guard. On a miss the counts omit the continuation.
The empty mask is -. These formulas count Lean events on the given
graph. They say nothing about the cost of this Python computation.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import sys

Pair = tuple[int, int, int, int]


@dataclass(frozen=True)
class Screen:
    n: int
    mask: str
    saturated: bool
    depth: int
    scan: int
    check: int

    @property
    def front(self) -> int:
        return self.scan + 1 + self.check

    @property
    def dispatched(self) -> int:
        return self.front + 2

    def counts(self) -> tuple[int, ...]:
        """Tally the event kinds in Execution.Event order."""
        n, m, q, d = self.n, len(self.mask), self.mask.count("1"), self.depth
        return (
            3 + 3*n + 9*m + 3*q + d,     # arithmetic
            2 + 9*m + q + d,              # compare
            0, 0,                         # field, zeroTest
            1 + 3*m,                      # logic
            2 + 15*m + 6*q + d,           # load
            3*n + m + 5*q,                # store
            16 + n + 43*m + 17*q + 2*d,  # assign
            7 + 3*n + 16*m + q + 2*d,    # guard
        )

    def line(self) -> str:
        status = "optimal" if self.saturated else "continue"
        counts = self.counts()
        if self.dispatched != sum(counts):
            raise AssertionError("Event tally mismatch")
        return " ".join(map(str, (self.mask or "-", status, self.dispatched, *counts)))


def screen(n: int, pairs: list[Pair]) -> Screen:
    """Compute the reverse greedy forest and exact scalar counts.

    Depth means the number of strict parent links followed. All four
    walks precede any update. A rejected pair also pays for every walk.
    The solver uses union by size, without path compression.
    """
    if n < 0 or any(len(p) != 4 or any(v < 0 or v >= n for v in p) for p in pairs):
        raise ValueError("Invalid endpoint array")
    parent = list(range(n))
    weight = [1] * n
    m = len(pairs)
    mask = ["0"] * m
    depth = 0
    q = 0

    def root(v: int) -> int:
        nonlocal depth
        while parent[v] != v:
            depth += 1
            v = parent[v]
        return v

    def link(child: int, target: int) -> None:
        parent[child] = target
        weight[target] += weight[child]

    for i in range(m - 1, -1, -1):
        a, b, c, d = map(root, pairs[i])
        # On equal sizes the first endpoint becomes the child.
        if weight[a] > weight[b]:
            a, b = b, a
        c, d = (b if c == a else c), (b if d == a else d)
        if a == b or c == d:
            continue
        link(a, b)
        if weight[c] > weight[d]:
            c, d = d, c
        link(c, d)
        mask[i] = "1"
        q += 1

    # Scan.lean and Find.lean give 86 + 7*depth_i + 31*accepted_i per
    # body. The mask initialization and loop overhead add 5 per pair.
    scan = 14 + 10*n + 91*m + 7*depth + 31*q
    # Count.lean gives 3 + 2*accepted_i per body, plus loop control.
    check = 14 + 5*m + 2*q
    return Screen(n, "".join(mask), q == m or n <= 2*q + 2, depth, scan, check)


def parse(line: str) -> tuple[int, list[Pair]]:
    words = line.rstrip("\r\n").split(" ")
    if not words or any(not x.isascii() or not x.isdigit() for x in words):
        raise ValueError("Expected natural numbers")
    n, *data = map(int, words)
    if len(data) % 4:
        raise ValueError("Expected groups of four endpoints")
    return n, [(data[j], data[j+1], data[j+2], data[j+3]) for j in range(0, len(data), 4)]


def main() -> None:
    flags = argparse.ArgumentParser(description=__doc__)
    flags.add_argument("--batch", type=argparse.FileType("r", encoding="utf8"),
                       default=sys.stdin)
    for line in flags.parse_args().batch:
        try:
            print(screen(*parse(line)).line())
        except ValueError:
            print("invalid")


if __name__ == "__main__":
    main()
