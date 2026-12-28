"""Check masks, termination decisions and the full ordered scalar trace of Screen.

Use lake env python3 -B examples/compare_screen.py after building GMP.
With --extended, also run the larger graph families and 101 depth tests.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory
from typing import Iterator

from compare import Graph, best, forest, greedy, mask, require, suite
from screen_reference import screen


def extra() -> Iterator[Graph]:
    yield 9, [(0, 4, 0, 2), (3, 7, 8, 7), (1, 3, 5, 7), (4, 5, 6, 7), (0, 1, 2, 3)]
    gen = random.Random(9227)
    for _ in range(100):
        n, m = gen.randint(5, 256), gen.randint(20, 100)
        yield n, [tuple(gen.randrange(n) for _ in range(4)) for _ in range(m)]


# A arithmetic, C comparison, F field, Z zero test, B logic, L load,
# S store, X assignment, G guard. The first branch does not use F or Z.
EDGE = "LXAXLX"
LABELS = "AX" + EDGE + "XAX" + EDGE + "X"
SMALLER = "LXLXCG"
TRIAL = SMALLER + "X" + "CGX"*2
SAFE = "CXBX"*2 + "B"
ATTACH = "LXLXAXSXSX"
COMMIT = ATTACH + "X" + SMALLER + "X" + ATTACH
ACCEPT = COMMIT + "XSX"


def fill(n: int) -> str:
    return "GSA"*n + "G"


def trace(case: Graph, accepted: set[int]) -> str:
    """Reconstruct execution order using successful trials from DFS alone."""
    n, pairs = case
    m = len(pairs)
    parent = list(range(n))
    members = [{i} for i in range(n)]
    tape = ["LXAX", fill(n), "X", "GXSA"*n, "G", "X", fill(n), "XX", fill(m), "X"]

    def walk(v: int) -> None:
        tape.append("LX")
        while True:
            tape.append("GLXCXG")
            if parent[v] == v:
                return
            tape.append("A")
            v = parent[v]

    def unite(a: int, b: int) -> None:
        # Use explicit components to find current representatives.
        x = next(j for j in range(n) if a in members[j])
        y = next(j for j in range(n) if b in members[j])
        if len(members[x]) > len(members[y]):
            x, y = y, x
        members[y].update(members[x])
        members[x].clear()
        parent[x] = y

    for i in reversed(range(m)):
        tape.extend(("G", "AXAX", LABELS, "X"))
        for j in (0, 2):
            for endpoint in (pairs[i][j], pairs[i][j+1]):
                walk(endpoint)
                tape.append("X")
            tape.append("X")
        tape.extend(("X", TRIAL, "X", SAFE, "G"))
        if i in accepted:
            a, b, c, d = pairs[i]
            unite(a, b)
            unite(c, d)
            tape.append(ACCEPT)
        tape.append("A")
    tape.extend(("GX", "LX"))
    for i in range(m):
        tape.append("GLXG")
        if i in accepted:
            tape.append("AX")
        tape.append("A")
    tape.extend(("GX", "CXAXAXCXBX", "XG"))
    return "".join(tape)


def check(case: Graph, reply: str, exhaustive: bool) -> tuple[int, int]:
    n, pairs = case
    m = len(pairs)
    ref = screen(n, pairs)
    header, sep, events = reply.rpartition(" ")
    require(bool(sep) and ref.line() == header, f"Expected {ref.line()}")
    chosen = mask(header.split()[0], m)
    reverse = greedy(n, pairs[::-1])
    require(chosen == [m-1-j for j in reversed(reverse)], "Graph search mismatch")
    expected = trace(case, {m-1-j for j in reverse})
    require(len(events) == ref.dispatched == len(expected), "Trace length mismatch")
    if events != expected:
        first = next(i for i, (a, b) in enumerate(zip(events, expected)) if a != b)
        raise ValueError(f"Event {first} differs. Expected {expected[first]}, got {events[first]}")
    require(forest(n, pairs, chosen), "The mask contains a cycle")
    limit = min(m, max(0, n-1)//2)
    require(ref.saturated == (len(chosen) == limit), "Stopping test mismatch")
    width = max(0, 2*n-1).bit_length()
    require(ref.dispatched <= 32 + 10*n + 105*m + 28*m*width, "Cost bound")
    if not exhaustive:
        return int(ref.saturated), 0
    opt = best(n, pairs)
    require(len(chosen) <= opt, "Impossible size")
    if ref.saturated:
        require(len(chosen) == opt, "Premature stop")
    return int(ref.saturated), int(len(chosen) < opt)


def main() -> None:
    flags = argparse.ArgumentParser(description=__doc__)
    flags.add_argument("--extended", action="store_true")
    args = flags.parse_args()
    cases = list(suite(args.extended))
    count = len(cases)
    if args.extended:
        cases.extend(extra())
    bad = ["0 0 0 0 0", "2 0 1 1", "3 1 2 2 3", "5 3 2 1 0 4",
           "2 -1 1 0 1", "1 0 b 0 0", ""]
    print(f"Testing {len(cases)} graphs and {len(bad)} malformed inputs.", flush=True)
    with TemporaryDirectory() as tmp:
        data = Path(tmp) / "cases.txt"
        with data.open("w", encoding="ascii") as out:
            for n, pairs in cases:
                print(n, *(x for p in pairs for x in p), file=out)
            for row in bad:
                print(row, file=out)
        program = Path(__file__).with_name("Screen.lean")
        cmd = ["lean", "-DwarningAsError=true", "--run", str(program), "--events", "--batch", str(data)]
        answers = subprocess.check_output(cmd, text=True, encoding="utf-8").splitlines()
    require(len(answers) == len(cases) + len(bad), "Unexpected number of answers")
    require(answers[len(cases):] == ["invalid"] * len(bad), "Malformed input accepted")
    hits = gaps = further = 0
    for i, case in enumerate(cases):
        try:
            hit, gap = check(case, answers[i], i < count)
        except (IndexError, ValueError, AssertionError) as ex:
            raise SystemExit(f"Case {i} failed. Input {case}. Got {answers[i][:100]}. {ex}") from ex
        if i < count:
            hits += hit
            gaps += gap
        else:
            further += hit
    size = sum(len(row.rsplit(" ", 1)[1]) for row in answers[:len(cases)])
    print(f"All masks, decisions, counts and {size} scalar events agree in order.")
    print(f"Checked all subsets on {count} graphs. {hits} stops, "
          f"{count-hits-gaps} optimal guesses on continuation, {gaps} suboptimal ones.")
    if args.extended:
        print(f"Additional depth tests, {further} stops on {len(cases)-count} graphs.")


if __name__ == "__main__":
    main()
