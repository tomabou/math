#!/usr/bin/env python3
"""Isolated compilation and kernel replay of the SEDC declarations."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
LIB = ROOT.parent / "weighted-edmonds"
PIN = "cf98b26bd5fb8ec811073640adf90ed7b0bdd3be4bfebfa9cb51a197caea286e"
MAIN = "SEDC"
THEOREM = "SEDC.shortest_even_directed_cycle"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


def check_sources(directory):
    paths = set()
    for line in (directory / "SHA256SUMS").read_text(encoding="utf8").splitlines():
        sha, name = line.split("  ", 1)
        if digest(directory / name) != sha:
            raise SystemExit("Source digest mismatch for " + str(directory / name))
        paths.add(Path(name))
    return paths


def project():
    if digest(LIB / "SHA256SUMS") != PIN:
        raise SystemExit("The sibling weighted-edmonds project differs from the pinned version")
    check_sources(LIB)
    paths = check_sources(ROOT)
    sources = [Path(MAIN + ".lean"), *sorted(Path(MAIN).rglob("*.lean"))]
    if not set(sources + [Path("checks/Audit.lean")]).issubset(paths):
        raise SystemExit("The digest list omits a Lean source")
    files = {".".join(p.with_suffix("").parts): p for p in sources}
    imports = {name: re.findall(r"^import (SEDC[\w.]*)\s*$",
                                path.read_text(encoding="utf8"), re.M)
               for name, path in files.items()}
    reached = set()
    pending = [MAIN]
    while pending:
        mod = pending.pop()
        if mod not in reached:
            reached.add(mod)
            pending.extend(imports[mod])
    if set(files) != reached:
        raise SystemExit("Modules outside the import closure " + str(set(files) - reached))
    return files, imports


def check_log(proc, name):
    if proc.stdout:
        print(proc.stdout, end="", flush=True)
    if proc.returncode or "sorryAx" in proc.stdout:
        raise SystemExit("Lean rejected " + name)
    if name == MAIN:
        match = re.search(r"'" + re.escape(THEOREM) + r"' depends on axioms:\s*\[([^\]]*)\]",
                          proc.stdout)
        if not match or {s.strip() for s in match[1].split(",")} != ALLOWED:
            raise SystemExit("Unexpected or missing axiom report for " + THEOREM)


def isolated(files, imports, out, jobs, replay, fresh):
    # Put the empty directory first and remove every previously built SEDC.
    # Keep the pinned library, Mathlib and toolchain paths.
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    paths = [Path(p).resolve() for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    deps = [p for p in paths if not (p / MAIN).exists() and not (p / (MAIN + ".olean")).exists()]
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *deps]))

    def check(name):
        src = files[name]
        obj = (out / src).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        proc = subprocess.run(["lean", "-DwarningAsError=true", "-o", str(obj), str(src)],
                              env=env, encoding="utf8", stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        check_log(proc, name)

    order = TopologicalSorter(imports)
    order.prepare()
    active = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            for name in order.get_ready():
                active[pool.submit(check, name)] = name
            done, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in done:
                name = active.pop(future)
                future.result()
                order.done(name)
                print("Checked", name, flush=True)

    subprocess.run(["lean", "-DwarningAsError=true", "checks/Audit.lean"],
                   env=env, check=True)
    if replay:
        subprocess.run(["leanchecker", "-v", MAIN], cwd=out, env=env, check=True)
    if fresh:
        subprocess.run(["leanchecker", "--fresh", MAIN], cwd=out, env=env, check=True)


def main():
    os.chdir(ROOT)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", type=int, default=2, help="maximum number of Lean processes")
    parser.add_argument("--sources-only", action="store_true", help="check digests and imports")
    parser.add_argument("--replay", action="store_true", help="replay project declarations")
    parser.add_argument("--fresh", action="store_true", help="replay the root including imports")
    args = parser.parse_args()
    if args.j < 1 or (args.sources_only and (args.replay or args.fresh)):
        parser.error("invalid verification mode or parallelism")
    files, imports = project()
    print("Verified source digests and import closure.", flush=True)
    if args.sources_only:
        return
    subprocess.run(["lean", "--version"], check=True)
    with tempfile.TemporaryDirectory(prefix="sedc-") as directory:
        isolated(files, imports, Path(directory).resolve(), args.j, args.replay, args.fresh)
    print("Verified", THEOREM, "in", len(files), "modules.")


if __name__ == "__main__":
    main()
