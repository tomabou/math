"""Compare the four stopping tests with direct graph search and scalar traces.

Use lake env python3 -B examples/compare_certified.py from the repository.
The default suite covers each possible exit and the miss after four tests.
Use --extended to include all larger families from compare.py.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from compare import Graph, best, forest, greedy, require, suite
from compare_screen import ACCEPT, LABELS, SAFE, TRIAL, fill, trace


def start(n: int, m: int) -> str:
    return fill(n) + "X" + "GXSA"*n + "GX" + fill(n) + "XX" + fill(m)


def connected(n: int, pairs: list, chosen: list[int]) -> bool:
    """Independently label the components of the proposed solution by DFS."""
    adj = [[] for _ in range(n)]
    for i in chosen:
        a, b, c, d = pairs[i]
        for x, y in ((a, b), (c, d)):
            adj[x].append(y)
            adj[y].append(x)
    label = [-1]*n
    for v in range(n):
        if label[v] >= 0:
            continue
        stack = [v]
        while stack:
            x = stack.pop()
            if label[x] < 0:
                label[x] = v
                stack.extend(adj[x])
    return all(label[a] == label[b] and label[c] == label[d] for a, b, c, d in pairs)


class Trial:
    """DFS decides feasibility. Union by size is needed only for walk lengths."""

    def __init__(self, g: Graph):
        self.n, self.pairs = g
        self.chosen: list[int] = []
        self.parent = list(range(self.n))
        self.links = 0
        self.size = [1]*self.n

    def root(self, x: int) -> int:
        while self.parent[x] != x:
            x = self.parent[x]
        return x

    def join(self, x: int, y: int) -> None:
        a, b = self.root(x), self.root(y)
        require(a != b, "DFS allowed a cycle")
        if self.size[a] > self.size[b]:
            a, b = b, a
        self.parent[a] = b
        self.size[b] += self.size[a]

    def walk(self, x: int) -> str:
        d = 0
        while self.parent[x] != x:
            x = self.parent[x]
            d += 1
        self.links += d
        return "LX" + "GLXCXGA"*d + "GLXCXG"

    def endpoints(self, i: int) -> str:
        a, b, c, d = self.pairs[i]
        return (LABELS + "X" + self.walk(a) + "X" + self.walk(b) + "XX"
                + self.walk(c) + "X" + self.walk(d) + "XX")

    def offer(self, i: int) -> str:
        text = self.endpoints(i) + "X" + TRIAL + "X" + SAFE + "G"
        if forest(self.n, self.pairs, self.chosen + [i]):
            a, b, c, d = self.pairs[i]
            self.join(a, b)
            self.join(c, d)
            self.chosen.append(i)
            text += ACCEPT
        return text


def span(g: Graph, increasing: bool) -> tuple[list[int] | None, str]:
    n, pairs = g
    m = len(pairs)
    t = Trial(g)
    tape = ["LXAX", start(n, m), "X"]
    for i in range(m) if increasing else reversed(range(m)):
        tape.extend(("G" if increasing else "GAXAX", t.offer(i), "A"))
    tape.append("GX")
    for i in range(m):
        tape.extend(("G", t.endpoints(i), "X", "CXCXBXB", "XA"))
    tape.append("GXG")
    events = "".join(tape)
    amount = 18 + 10*n + (155 if increasing else 159)*m + 31*len(t.chosen) + 7*t.links
    require(len(events) == amount, "Spanning cost formula")
    return (t.chosen if connected(n, pairs, t.chosen) else None), events


def candidate(g: Graph, j: int) -> tuple[list[int], str, int]:
    n, pairs = g
    m = len(pairs)
    t = Trial(g)
    tape = [start(n, m), "X"]
    for i in range(m):
        tape.append("GAXAXCG")
        if (j >> i) & 1:
            tape.append(t.offer(i))
        tape.append("A")
    tape.append("GX")
    for i in range(m):
        tape.append("GLXGAXA" if i in t.chosen else "GLXGA")
    tape.append("G")
    events = "".join(tape)
    amount = 12 + 10*n + 16*m + 82*j.bit_count() + 33*len(t.chosen) + 7*t.links
    require(len(events) == amount, "Trial cost formula")
    return t.chosen, events, t.links


def last(g: Graph, cutoff: int = 8) -> tuple[list[int] | None, str]:
    m = len(g[1])
    if m > cutoff:
        miss = "LXAXCG" + fill(m) + "XG"
        require(len(miss) == 9 + 3*m, "Cutoff cost formula")
        return None, miss
    tape = ["LXAXCG", "GAXA"*m, "GX", fill(m), "X"]
    winner: list[int] = []
    total_pairs = total_links = 0
    for j in range(2**m):
        chosen, es, links = candidate(g, j)
        total_pairs += len(chosen)
        total_links += links
        if len(chosen) > len(winner):
            winner = chosen
        tape.extend(("G", es, "XCGA"))
    tape.append("GXG")
    events = "".join(tape)
    amount = 13 + 7*m + 2**m*(17 + 10*g[0] + 57*m) + 33*total_pairs + 7*total_links
    require(len(events) == amount, "All trials cost formula")
    return winner, events


def predict(g: Graph, cutoff: int = 8) -> tuple[list[int] | None, list[str]]:
    n, pairs = g
    m = len(pairs)
    initial = [m-1-i for i in greedy(n, pairs[::-1])]
    parts = [trace(g, set(initial))]
    if len(initial) == min(m, max(n-1, 0)//2):
        return initial, parts
    for increasing in (False, True):
        answer, tape = span(g, increasing)
        parts.append(tape)
        if answer is not None:
            return answer, parts
    answer, tape = last(g, cutoff)
    parts.append(tape)
    return answer, parts


def distinguished() -> list[Graph]:
    four = [(0, 1, 2, 3), (0, 1, 1, 2), (2, 3, 3, 4), (0, 1, 3, 4)]
    simple = [(0, 4, 1, 4), (0, 1, 0, 2), (1, 3, 3, 4), (1, 2, 2, 4)]
    large = [tuple(v+k for v in row) for k in (0, 5, 10) for row in simple]
    data = [(0, 1, 0, 2), (0, 3, 0, 4), (0, 7, 0, 6), (0, 9, 0, 10),
            (0, 11, 0, 12), (0, 13, 0, 14), (6, 5, 1, 9), (6, 5, 0, 2),
            (0, 5, 0, 3), (0, 4, 0, 1), (5, 8, 0, 7), (0, 10, 0, 11),
            (0, 12, 0, 13), (15, 16, 0, 14), (17, 18, 0, 9)]
    loop = [(0, 0, 0, 1)]
    return [(0, []), (5, four[:3]), (19, data), (19, data[::-1]), (5, simple),
            (15, large), (5, simple+loop*4), (5, simple+loop*5), (5, four),
            (5, four*2), (7, [(0, 1, 0, 2), (0, 3, 0, 4), (1, 5, 0, 1),
                              (0, 5, 0, 2), (4, 5, 0, 1), (5, 6, 0, 3)])]


def check(g: Graph, line: str) -> tuple[int, int]:
    n, pairs = g
    m = len(pairs)
    mask, status, cost, lengths, events = line.split()
    answer, parts = predict(g)
    expected = "".join(parts)
    if expected != events:
        mismatch = next((i+1 for i, (a, b) in enumerate(zip(events, expected)) if a != b),
                        1+min(len(events), len(expected)))
        raise ValueError(f"First different event {mismatch}")
    require(int(cost) == len(events), "Incorrect total operation count")
    require([len(t) for t in parts] == list(map(int, lengths.split("+"))), "Different stage lengths")
    if answer is None:
        require((status, mask) == ("continue", "-") and m > 8, "Unexpected continuation")
        return 0, len(events)
    wanted = "".join("1" if i in answer else "0" for i in range(m)) or "-"
    require((status, mask) == ("optimal", wanted), "Wrong status or mask")
    require(forest(n, pairs, answer) and len(answer) == best(n, pairs), "Incorrect maximum")
    return len(parts), len(events)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true")
    args = parser.parse_args()
    cases = distinguished() + list(suite(args.extended))
    bad = ["0 0 0 0 0", "2 0 1 1", "3 1 2 2 3", "5 3 2 1 0 4", "2 -1 1 0 1", "1 0 b 0 0", ""]
    exits = [0]*5
    total = 0
    program = Path(__file__).with_name("Certified.lean")
    print(f"Testing {len(cases)} graphs and {len(bad)} malformed inputs.", flush=True)
    with TemporaryDirectory() as tmp:
        data = Path(tmp) / "cases.txt"
        with data.open("w", encoding="ascii") as out:
            for n, pairs in cases:
                print(n, *(x for p in pairs for x in p), file=out)
            for row in bad:
                print(row, file=out)
        cmd = ["lean", "-DwarningAsError=true", "--run", str(program), "--events", "--batch", str(data)]
        with subprocess.Popen(cmd, text=True, encoding="utf-8", stdout=subprocess.PIPE) as proc:
            if proc.stdout is None:
                raise RuntimeError("Missing Lean output")
            for i, g in enumerate(cases):
                line = proc.stdout.readline()
                try:
                    step, size = check(g, line)
                except (IndexError, ValueError) as ex:
                    proc.terminate()
                    raise SystemExit(f"Case {i} failed. Input {g}. Got {line[:100]}. {ex}") from ex
                exits[step] += 1
                total += size
            require(proc.stdout.read().splitlines() == ["invalid"]*len(bad), "Malformed input check failed")
            require(proc.wait() == 0, "Lean failed")
    require(all(exits), "Some test exits were never reached")
    print(f"Verified every mask, stage boundary, decision and {total} ordered scalar events.")
    print(f"Exits in order {exits[1:]}. Continuations {exits[0]}.")


if __name__ == "__main__":
    main()
