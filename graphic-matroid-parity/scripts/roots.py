"""Print the imports needed by GMP.lean. Use --check to inspect an existing root."""

from __future__ import annotations

import argparse
from graphlib import CycleError, TopologicalSorter
from pathlib import Path
import re
import sys

IMPORT = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.]+)\b", re.M)


def named_sources(base: Path) -> dict[str, Path]:
    files = {}
    for path in sorted(base.rglob("*.lean")):
        name = ".".join(path.with_suffix("").parts)
        # A.B.lean and A/B.lean would otherwise silently share a dictionary key.
        if name in files:
            raise SystemExit(f"Ambiguous Lean module {name}: {files[name]} and {path}")
        files[name] = path
    return files


def modules() -> dict[str, Path]:
    files = named_sources(Path("GMP"))
    if not files:
        raise SystemExit("Run this command from the package root containing GMP/.")
    return files


def read_imports(p: Path) -> set[str]:
    # The project consistently places one import on a separate line.
    return set(IMPORT.findall(p.read_text("utf-8")))


def project_imports(p: Path) -> set[str]:
    return {m for m in read_imports(p) if m == "GMP" or m.startswith("GMP.")}


def roots(files: dict[str, Path]) -> list[str]:
    graph = {m: project_imports(p) for m, p in files.items()}
    imported = set().union(*graph.values())
    if missing := imported - files.keys():
        raise SystemExit("Missing or recursive imports: " + ", ".join(sorted(missing)))
    try:
        TopologicalSorter(graph).prepare()
    except CycleError as e:
        raise SystemExit(f"Import cycle: {e.args[1]}") from e
    return sorted(files.keys() - imported)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check GMP.lean coverage")
    parser.add_argument("--missing", action="store_true", help="only print absent imports")
    args = parser.parse_args()
    files = modules()
    needed = roots(files)
    if args.check or args.missing:
        root = Path("GMP.lean")
        if not root.is_file():
            raise SystemExit("Missing GMP.lean")
        included = project_imports(root)
        if unknown := included - files.keys():
            raise SystemExit("Unrecognized imports: " + ", ".join(sorted(unknown)))
        needed = [m for m in needed if m not in included]
    for name in needed:
        print("import", name)
    if args.check and needed:
        raise SystemExit("GMP.lean is missing the imports listed above.")
    print(f"Scanned {len(files)} GMP submodules.", file=sys.stderr)


if __name__ == "__main__":
    main()
