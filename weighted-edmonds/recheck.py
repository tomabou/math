#!/usr/bin/env python3
"""Clean Lean verification. Run with lake env python3 recheck.py after fetching Mathlib."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
os.chdir(root)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("-j", type=int, default=2, help="concurrent Lean processes")
parser.add_argument("--replay", action="store_true", help="also replay project declarations in the kernel")
args = parser.parse_args()
if args.j < 1:
    parser.error("-j must be positive")

for line in Path("SHA256SUMS").read_text(encoding="utf8").splitlines():
    digest, name = line.split("  ", 1)
    if hashlib.sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit("Changed file: " + name)

main = "WeightedEdmonds"
target = main + ".strong_degree"
allowed = {"propext", "Classical.choice", "Quot.sound"}
sources = [Path(main + ".lean"), *sorted(Path(main).rglob("*.lean"))]
files = {".".join(path.with_suffix("").parts): path for path in sources}
imports = {m: re.findall(r"^import (WeightedEdmonds[\w.]*)$", f.read_text(encoding="utf8"), re.M)
           for m, f in files.items()}
seen = set()
def visit(m):
    if m not in seen:
        seen.add(m)
        for dep in imports[m]:
            visit(dep)
visit(main)
if seen != set(files):
    raise SystemExit("Unexpected modules: " + str(set(files) - seen))

def check(m):
    f = files[m]
    obj = (out / f).with_suffix(".olean")
    obj.parent.mkdir(exist_ok=True, parents=True)
    proc = subprocess.run(["lean", "-DwarningAsError=true", "-o", str(obj), str(f)], env=env,
                          encoding="utf8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.stdout:
        print(proc.stdout, end="", flush=True)
    if proc.returncode or "sorryAx" in proc.stdout:
        raise SystemExit("Lean rejected " + m)
    if m == main:
        match = re.search(r"'" + re.escape(target) + r"' depends on axioms:\s*\[([^\]]*)\]", proc.stdout)
        if not match or {s.strip() for s in match[1].split(",")} != allowed:
            raise SystemExit("Unexpected or missing main theorem axiom report")

subprocess.run(["lean", "--version"], check=True)
with tempfile.TemporaryDirectory(prefix="edmonds-") as directory:
    out = Path(directory).resolve()
    # Keep dependencies from Lake, exclude existing builds of this project.
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    paths = [Path(p).resolve() for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [out, *paths]
                                     if p == out or not ((p / (main + ".olean")).exists()
                                     or (p / main).exists()))
    order = TopologicalSorter(imports)
    order.prepare()
    active = {}
    with ThreadPoolExecutor(max_workers=args.j) as pool:
        while order.is_active():
            for m in order.get_ready():
                active[pool.submit(check, m)] = m
            done, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in done:
                m = active.pop(future)
                future.result()
                order.done(m)
                print("Checked", m, flush=True)
    if args.replay:
        subprocess.run(["leanchecker", "-v", main], cwd=out, env=env, check=True)
print("Verified", target, "in", len(sources), "modules.")
