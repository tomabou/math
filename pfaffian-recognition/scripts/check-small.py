#!/usr/bin/env python3
"""Compare equations (1) and (7) with signed permutations for n <= 6.

This independent finite check enumerates matchings. It deliberately bypasses
the common center construction. It uses only the Python 3.10+ standard library.
"""

from itertools import combinations


def pairings(vertices):
    """Enumerate each perfect pairing once, including the empty pairing."""
    if not vertices:
        yield ()
        return
    for i, partner in enumerate(vertices[1:], start=1):
        for rest in pairings(vertices[1:i] + vertices[i + 1:]):
            yield ((vertices[0], partner),) + rest


def term(matching, orientation):
    """Compute the sign bit directly from the oriented endpoint sequence."""
    order = []
    for bit, edge in reversed(matching):
        order.extend(edge[::-1] if orientation & bit else edge)
    return sum(a > b for a, b in combinations(order, 2)) % 2


def table(n, edges, size):
    """Use one bit per orientation of the complete graph, little endian."""
    labels = {edge: 1 << i for i, edge in enumerate(edges)}
    for matching in pairings(tuple(range(n))):
        pairs = tuple((labels[edge], edge) for edge in matching)
        signs = bytearray((size + 7) // 8)
        for orientation in range(size):
            if term(pairs, orientation):
                signs[orientation // 8] |= 1 << (orientation % 8)
        crossing = sum(i < k < j < l for (i, j), (k, l) in combinations(matching, 2))
        yield sum(bit for bit, _ in pairs), crossing % 2, int.from_bytes(signs, "little")


def project(columns, rows):
    """The first two bits of a column are lambda and s."""
    for _ in range(len(columns)):
        for v in columns:
            row = next((r for r in rows if (v & r).bit_count() % 2), None)
            if row is not None:
                break
        else:
            break
        count = sum(map(bool, columns))
        columns = [w ^ v if (w & row).bit_count() % 2 else w for w in columns]
        assert sum(map(bool, columns)) < count
    assert all((r & w).bit_count() % 2 == 0 for r in rows for w in columns)
    return next((w for w in columns if w & 1), None)


def check(n):
    edges = tuple(combinations(range(n), 2))
    size = 1 << len(edges)
    all_bits = (1 << size) - 1
    data = tuple(table(n, edges, size))
    missing, failures = 0, 0
    for graph in range(size):
        # Bits on absent edges have no effect on any term.
        positive = negative = all_bits
        rows = []
        for mask, crossing, signs in data:
            if mask & graph == mask:
                positive &= all_bits ^ signs
                negative &= signs
                rows.append((mask << 2) | 2 | crossing)
        missing += not rows
        columns = [1, 2] + [4 << i for i in range(len(edges)) if graph & (1 << i)]
        witness = project(columns, rows)
        assert (witness is not None) == bool(positive | negative), (n, graph)
        if witness is None:
            failures += 1
        else:
            orientation = witness >> 2
            assert orientation & graph == orientation
            compatible = negative if witness & 2 else positive
            assert (compatible >> orientation) & 1, (n, graph, witness)
    print(f"{n:2} {size:8} {missing:18} {size - failures:12} {failures:12}")
    return size


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    print(" n   graphs   without matching    Pfaffian    rejected")
    total = sum(check(n) for n in range(7))
    print(f"All {total} labelled simple graphs passed.")
