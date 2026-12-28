"""Cross-check small inputs using a direct graph test and all subsets.

From the package root after 'lake build GMP', run
    lake env python3 -B examples/compare.py
or add --extended for the larger family described in the example guide.
The comparisons are independent regression checks. No timing inference
is made from the reference solver or from the Python process.
"""

from __future__ import annotations

import argparse
from itertools import combinations, product
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory
from typing import Iterable, Iterator

Pair = tuple[int, int, int, int]
Graph = tuple[int, list[Pair]]


def forest(n: int, pairs: list[Pair], indices: Iterable[int]) -> bool:
    """Detect cycles on edge occurrences. Skip only the incoming occurrence."""
    adj: list[list[tuple[int, int]]] = [[] for _ in range(n)]
    for i in indices:
        a, b, c, d = pairs[i]
        for label, u, v in ((2 * i, a, b), (2 * i + 1, c, d)):
            adj[u].append((v, label))
            adj[v].append((u, label))
    reached = [False] * n

    def visit(x: int, parent: int) -> bool:
        reached[x] = True
        for y, label in adj[x]:
            if parent == label:
                continue
            if reached[y] or not visit(y, label):
                return False
        return True

    return all(reached[x] or visit(x, -1) for x in range(n))


def best(n: int, pairs: list[Pair]) -> int:
    """Compare every subset against the direct graph predicate."""
    return max(k for k in range(len(pairs) + 1)
               for subset in combinations(range(len(pairs)), k)
               if forest(n, pairs, subset))


def greedy(n: int, pairs: list[Pair]) -> list[int]:
    chosen: list[int] = []
    for i in range(len(pairs)):
        if forest(n, pairs, [*chosen, i]):
            chosen.append(i)
    return chosen


def compress(pairs: list[Pair]) -> tuple[int, list[int], list[int]]:
    seen = set()
    labels = []
    ends = []
    for i, (a, b, c, d) in enumerate(pairs):
        e, f = sorted((tuple(sorted((a, b))), tuple(sorted((c, d)))))
        if a == b or c == d or e == f or (e, f) in seen:
            continue
        seen.add((e, f))
        labels.append(i)
        ends.extend(pairs[i])
    active = sorted(set(ends))
    return len(active), labels, [active.index(x) for x in ends]


def fixtures() -> Iterator[Graph]:
    for n in range(10):
        yield n, []
    yield 4, [(0, 1, 1, 2), (2, 3, 3, 0)]
    yield 5, [(0, 1, 2, 3), (0, 1, 1, 2), (2, 3, 3, 4)]
    yield 5, [(0, 1, 2, 3), (0, 2, 1, 2), (2, 4, 3, 4)]
    yield 9, [(6, 3, 3, 2), (0, 0, 3, 7), (8, 2, 6, 8),
              (2, 3, 3, 6), (5, 7, 7, 5)]
    # A path matching represented by pairs of spokes. After the greedy
    # pass, the unique optimum differs on all 2*k+1 pairs.
    for k in (1, 2, 3):
        order = [*range(1, 2 * k, 2), *range(0, 2 * k + 1, 2)]
        yield 2 * k + 3, [(0, i + 1, 0, i + 2) for i in order]


def suite(extended: bool) -> Iterator[Graph]:
    yield from fixtures()
    for n in range(1, 4):
        for m in range(1, 3 if extended or n < 3 else 2):
            for rows in product(list(product(range(n), repeat=4)), repeat=m):
                yield n, list(rows)
    # Every nonloop pair of different edges, in increasing order.
    for n in range(4, 6 if extended else 5):
        edges = list(combinations(range(n), 2))
        pairs = [(*e, *f) for e, f in combinations(edges, 2)]
        for rows in combinations(pairs, 3):
            yield n, list(rows)
    # Randomness here chooses tests only. The solver is deterministic.
    gen = random.Random(261204817)
    for _ in range(1000 if extended else 80):
        n, m = gen.randrange(3, 9), gen.randrange(1, 7)
        rows = []
        for _ in range(m):
            if rows and gen.randrange(6) == 0:
                rows.append(tuple(reversed(gen.choice(rows))))
            elif gen.randrange(2):
                rows.append((*gen.sample(range(n), 2), *gen.sample(range(n), 2)))
            else:
                rows.append(tuple(gen.randrange(n) for _ in range(4)))
        yield n, rows


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def unpack(values: str) -> list[int]:
    return [] if values == "-" else list(map(int, values.split(",")))


def mask(s: str, m: int) -> list[int]:
    if m == 0 and s == "-":
        return []
    require(len(s) == m and set(s) <= {"0", "1"}, f"Invalid mask {s!r}")
    return [j for j, b in enumerate(s) if b == "1"]


def compare(n: int, pairs: list[Pair], reply: str) -> bool:
    m = len(pairs)
    answer, start, gt, ct, count, ids, ends = reply.split()
    result = mask(answer, m)
    selection = mask(start, m)
    require(forest(n, pairs, result), "Returned a cycle")
    require(len(result) == best(n, pairs), "Not maximum")
    require(selection == greedy(n, pairs), "Greedy mismatch")
    compressed = int(count), unpack(ids), unpack(ends)
    require(compressed == compress(pairs), "Compression mismatch")
    width = max(0, 2 * n - 1).bit_length()
    require(0 < int(gt) <= 15 + 10*n + 94*m + 28*m*width, "Greedy bound")
    require(0 < int(ct) <= 106 + 65*n + 605*m, "Compression bound")
    return len(selection) < len(result)


def main() -> None:
    flags = argparse.ArgumentParser(description=__doc__)
    flags.add_argument("--extended", action="store_true")
    args = flags.parse_args()
    cases = list(suite(args.extended))
    bad = ["0 0 0 0 0", "2 0 1 1", "3 1 2 2 3", "5 3 2 1 0 4", "2 -1 1 0 1"]
    program = Path(__file__).with_name("Reference.lean")
    print(f"Testing {len(cases)} graphs and {len(bad)} malformed inputs.", flush=True)
    with TemporaryDirectory() as tmp:
        data = Path(tmp) / "cases.txt"
        with data.open("w", encoding="ascii") as out:
            for n, pairs in cases:
                print(n, *(x for pair in pairs for x in pair), file=out)
            for row in bad:
                print(row, file=out)
        cmd = ["lean", "-DwarningAsError=true", "--run", str(program), str(data)]
        answers = subprocess.check_output(cmd, text=True, encoding="utf-8").splitlines()
    require(len(answers) == len(cases) + len(bad), "Unexpected number of answers")
    require(answers[len(cases):] == ["invalid"] * len(bad), "Malformed input accepted")
    gaps = 0
    for i, (n, pairs) in enumerate(cases):
        try:
            gaps += compare(n, pairs, answers[i])
        except (IndexError, ValueError) as ex:
            raise SystemExit(f"Failed on case {i}: {n}, {pairs}, {answers[i]} ({ex})") from ex
    print(f"All checks passed. The optimum beat the greedy pass on {gaps} graphs.")


if __name__ == "__main__":
    main()

