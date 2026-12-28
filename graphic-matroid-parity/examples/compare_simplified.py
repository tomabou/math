"""Compare simplification, all four tests and restoration with exact Lean event logs.

Use lake env python3 -B examples/compare_simplified.py from the repository.
Use --compare to check the adaptive mode alongside the fixed one.
Add --extended for larger families. No general solver is run on a miss.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from compare import Graph, best, forest, require, suite
from compare_screen import fill
from compare_certified import distinguished, predict


def sweep(n: int, body: str) -> str:
    return ("G" + body + "A")*n + "G"


EDGE = "LXAXLX"
PAIR = "AX" + EDGE + "XAX" + EDGE + "X"
KEY = PAIR + "XCGXCGXCGCG"
DIGIT = KEY + "X"
SAME_EDGE = "CXCXB"
SAME_PAIR = (SAME_EDGE + "X")*2 + "B"
FIRST = SAME_PAIR + "XBXCXB"
USABLE = "CXCX" + SAME_EDGE + "XBXBXB"
LOOKUP = "LX" + KEY
SURVIVOR = LOOKUP + "XAX" + LOOKUP + "X" + FIRST + "X" + USABLE + "XB"
MARKED = "LXC"
RENAME = "AXLXAXAXAXLXL"


def order(n: int, m: int) -> str:
    # Only the predicates depend on the key values. Both arms have identical events.
    identity = "LXAX" + fill(m) + "X" + sweep(m, "XS")
    count = fill(n) + "XLX" + sweep(m, "LX" + DIGIT + "XLXAXS")
    prefix = sweep(n, "LXAXSX") + "X"
    scatter = "LX" + fill(m) + "X" + sweep(m, "LX" + DIGIT + "XLXAXSXSX") + "X"
    return identity + ("X" + count + "X" + prefix + "X" + scatter)*4


def mark(n: int, flags: list[bool], test: str) -> str:
    return (fill(n) + "X" + "".join(
        "G" + test + "G" + ("LXS" if flag else "") + "A" for flag in flags
    ) + "G")


def number(flags: list[bool]) -> str:
    return ("LX" + (fill(len(flags)) + "X")*2 + "".join(
        "GLXCG" + ("AXSXSX" if flag else "") + "A" for flag in flags
    ) + "G")


def independent(g: Graph) -> tuple[Graph, list[int], str]:
    n, pairs = g
    m = len(pairs)
    # Normalize directly in Python and use a stable comparison sort.
    keys = [tuple(sorted((tuple(sorted((a, b))), tuple(sorted((c, d))))))
            for a, b, c, d in pairs]
    kept: list[int] = []
    seen = set()
    tests = []
    for i in sorted(range(m), key=keys.__getitem__):
        x, y = keys[i]
        fresh = x != y and x[0] != x[1] and y[0] != y[1] and (x, y) not in seen
        tests.append(fresh)
        seen.add((x, y))
        if fresh:
            kept.append(i)
    kept.sort()
    selected = set(kept)
    active = sorted({v for i in kept for v in pairs[i]})
    ranks = {v: j for j, v in enumerate(active)}
    graph = len(active), [tuple(ranks[v] for v in pairs[i]) for i in kept]
    a, k = len(active), len(kept)
    labels = [i in selected for i in range(m)]
    slots = [flag for flag in labels for _ in range(4)]
    vertices = [i in ranks for i in range(n)]
    pricing = (order(n, m) + "XLX" + mark(m, tests, SURVIVOR)
               + "XLX" + mark(n, slots, "AX" + MARKED)
               + "X" + number(labels) + "X" + number(vertices)
               + "XAX" + fill(4*k) + "X" + sweep(4*k, RENAME + "XS") + "X")
    require(len(pricing) == 106+59*n+504*m+101*k+6*a, "Simplification identity failed")
    return graph, kept, pricing


def check(g: Graph, line: str, adaptive: bool = False) -> tuple[int, int]:
    n, pairs = g
    m = len(pairs)
    mask, status, cost, events = line.split()
    graph, kept, expected = independent(g)
    a, k = graph[0], len(kept)
    # A bit length gives floor(log_4(volume)) without simulating the Lean loop.
    cutoff = 8
    extra = ""
    if adaptive:
        cutoff += ((n + m + 1).bit_length() - 1) // 2
        d = max(0, k - 8)
        extra = "LXAXAX"*2 + "GAXA"*d + "GXCXG"
        require(len(extra) == 4*d + 17, "Wrong volume-test price")
    expected += "X" + extra + "LXCG"
    export = "XLX" + fill(m) + "X" + sweep(m, MARKED + "XS")
    if not kept:
        selected = []
        expected += "LX" + fill(m) + export
        require(len(expected) == 120+59*n+517*m+len(extra), "Incorrect empty-wrapper cost")
        step = 1
    else:
        chosen, parts = predict(graph, cutoff)
        group = "".join(parts)
        expected += group
        if chosen is None:
            require((status, mask) == ("continue", "-") and k > cutoff, "Unexpected continuation")
            step = 0
            selected = None
        else:
            selected = [kept[i] for i in chosen]
            flags = [i in chosen for i in range(k)]
            expected += "XLX" + fill(k) + "X" + sweep(k, "LGXS")
            expected += "XLXLX" + mark(m, flags, MARKED) + export
            charge = 131+59*n+517*m+116*k+6*a+3*len(chosen)
            require(len(expected) == charge+len(group)+len(extra), "Incorrect nonempty-wrapper cost")
            step = 1+len(parts)
    if expected != events:
        mismatch = next((i for i, (x, y) in enumerate(zip(events, expected)) if x != y),
                        min(len(events), len(expected)))
        raise ValueError(f"Event {mismatch+1}, expected {expected[mismatch:mismatch+22]} "
                         f"and read {events[mismatch:mismatch+22]}.")
    require(int(cost) == len(events), "Wrong event count")
    if selected is not None:
        wanted = "".join("1" if i in selected else "0" for i in range(m)) or "-"
        require((status, mask) == ("optimal", wanted), "Wrong status or mask")
        require(forest(n, pairs, selected), "Cycle in original output")
        # The largest fixtures deliberately repeat many labels. Enumerate their distinct types.
        optimum = best(n, pairs) if m <= 16 else best(*graph)
        require(len(selected) == optimum, "Suboptimal number of selected labels")
    return step, len(expected)


def types() -> list[Graph]:
    hard = distinguished()[4][1]
    reverse = [tuple(reversed(row)) for row in hard]
    invalid = [(0, 0, 0, 1), (2, 1, 1, 2)]
    chain = [(3*i, 3*i+1, 3*i+1, 3*i+2) for i in range(9)]
    return [
        (6, [(0, 1, 1, 2), (2, 1, 1, 0), (1, 2, 0, 1)]),
        (4, invalid),
        (16, hard*3),
        (29, invalid + (hard+reverse)*32 + invalid),
        (27, chain),
        (30, invalid + chain + chain[::-1] + invalid),
    ]


def boundaries() -> list[Graph]:
    # Greedy from either end gets stuck on one label. The two middle
    # labels 1 and 2 form a feasible pair. All eleven types survive.
    hard = distinguished()[4][1]
    extra = [(0, 1, 0, 4), (0, 1, 1, 2), (0, 1, 1, 4), (0, 1, 2, 4),
             (0, 2, 0, 4), (0, 2, 1, 2), (0, 2, 1, 4)]
    rows = hard[:3] + extra + hard[3:]
    # Ten labels have volume 16. Eleven require 64. Increase volume from
    # 63 to 64 with either an isolated vertex or a duplicate pair.
    return [(5, rows[:k-1] + rows[-1:]) for k in (8, 9, 10)] + [
        (51, rows), (52, rows), (51, rows + [rows[0]])]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", action="store_true", help="also check the adaptive cutoff")
    parser.add_argument("--extended", action="store_true")
    args = parser.parse_args()
    cases = types() + distinguished() + list(suite(args.extended))
    if args.compare:
        cases += boundaries()
    boundary_steps = []
    bad = ["0 0 0 0 0", "2 0 1 1", "3 1 2 2 3", "5 3 2 1 0 4", "2 -1 1 0 1", "1 0 b 0 0", ""]
    exits = [0]*6
    total = 0
    dynamic = [0]*6
    second = gained = 0
    program = Path(__file__).with_name("Simplified.lean")
    print(f"Testing {len(cases)} graphs and {len(bad)} malformed inputs.", flush=True)
    with TemporaryDirectory() as tmp:
        data = Path(tmp) / "cases.txt"
        with data.open("w", encoding="ascii") as out:
            for n, pairs in cases:
                print(n, *(x for p in pairs for x in p), file=out)
            for row in bad:
                print(row, file=out)
        cmd = ["lean", "-DwarningAsError=true", "--run", str(program), "--events"]
        if args.compare:
            cmd.append("--compare")
        cmd.extend(["--batch", str(data)])
        with subprocess.Popen(cmd, text=True, encoding="utf-8", stdout=subprocess.PIPE) as proc:
            if proc.stdout is None:
                raise RuntimeError("Missing Lean output")
            for i, g in enumerate(cases):
                line = proc.stdout.readline()
                try:
                    fixed, sep, other = line.partition(" | ")
                    require(bool(sep) == args.compare, "Malformed comparison")
                    step, size = check(g, fixed)
                    if args.compare:
                        end, length = check(g, other, adaptive=True)
                        dynamic[end] += 1
                        second += length
                        if i >= len(cases) - 6:
                            boundary_steps.append((step, end))
                        if step != end:
                            require(step == 0 and end == 5, "Unexpected change of exit")
                            gained += 1
                        else:
                            require(fixed.split(" ", 2)[:2] == other.split(" ", 2)[:2], "Disagreeing masks")
                except (IndexError, ValueError) as ex:
                    proc.terminate()
                    raise SystemExit(f"Case {i} failed. Input {g}. Got {line[:100]}. {ex}") from ex
                exits[step] += 1
                total += size
                if args.extended and (i+1) % 2000 == 0:
                    print(f"Checked {i+1} cases.", flush=True)
            require(proc.stdout.read().splitlines() == ["invalid"]*len(bad), "Malformed input check failed")
            require(proc.wait() == 0, "Lean failed")
    require(all(exits), "Some test exits were never reached")
    print(f"Verified the lifted masks, decisions and {total} ordered scalar events.")
    print(f"Empty reductions {exits[1]}. Exits in order {exits[2:]}. Continuations {exits[0]}.")
    if args.compare:
        require(all(dynamic), "Incomplete adaptive coverage")
        require(boundary_steps == [(5, 5), (0, 5), (0, 5), (0, 0), (0, 5), (0, 5)],
                "Boundary examples changed their stopping decisions")
        print(f"Adaptive mode verified {second} ordered scalar events, including {gained} extra hits.")
        print(f"Empty reductions {dynamic[1]}. Exits in order {dynamic[2:]}. Continuations {dynamic[0]}.")


if __name__ == "__main__":
    main()
