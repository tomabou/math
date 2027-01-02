"""Match diagnostic output to the inventory of integer operations.

Only the first three fields of each row are identities from terms.
The Japanese category and explanation are review notes.
"""
from pathlib import Path
import argparse
import sys


def add_checked(table, triple, source):
    if len(triple) != 3 or not all(triple):
        raise ValueError(f"malformed key in {source}: {triple}")
    if triple in table:
        raise ValueError(f"duplicate key in {source}: {triple}")
    table.add(triple)


def review_rows(path):
    with path.open(encoding="utf-8") as stream:
        if len(next(stream).rstrip("\r\n").split("\t")) != 5:
            raise ValueError("expected five inventory columns")
        keys = set()
        for i, line in enumerate(stream, 2):
            cells = line.rstrip("\r\n").split("\t")
            if len(cells) != 5 or not all(cell.strip() for cell in cells):
                raise ValueError(f"expected a key and two review notes at {path}:{i}")
            add_checked(keys, tuple(cells[:3]), f"{path}:{i}")
        return keys


def compiled_rows(stream):
    keys = set()
    for i, line in enumerate(stream, 1):
        if line.startswith("EDGE\t"):
            add_checked(keys, tuple(line.rstrip("\r\n").split("\t")[1:]), f"trace line {i}")
    if not keys:
        raise ValueError("no EDGE records, run with NR15_INTEGERS=1")
    return keys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", nargs="?", type=argparse.FileType("r", encoding="utf-8"), default=sys.stdin)
    args = parser.parse_args()
    expected = review_rows(Path(__file__).resolve().parents[1] / "docs" / "IntegerUses15.tsv")
    found = compiled_rows(args.trace)
    if found != expected:
        print("only in the terms", sorted(found - expected)[:10], file=sys.stderr)
        print("only in the inventory", sorted(expected - found)[:10], file=sys.stderr)
        return 1
    by_kind = [sum(k[0].startswith(f"NR53.{kind}.") for k in found) for kind in ("Code", "Fixed")]
    if sum(by_kind) != len(found):
        raise ValueError("unexpected instruction category")
    print(f"{len(found)} distinct integer references matched (Code {by_kind[0]}, Fixed {by_kind[1]})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
