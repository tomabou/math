#!/usr/bin/env bash
# Supplemental replay using the Lean4Lean implementation. It is derived from Lean's kernel.
# Run from shortest-even-directed-cycle/ after the normal build.
#   git clone https://github.com/digama0/lean4lean.git /path/to/lean4lean
#   bash /path/to/replay-extra.sh /path/to/lean4lean
# This uses a temporary directory for the supplemental checker and audit.
# The main target is built with the checked-in Lake configuration.
set -euo pipefail
if [[ $# != 1 ]] || [[ ! -f checks/Audit.lean || ! -f SEDC.lean ]]; then
  echo "Run from shortest-even-directed-cycle with the path to a Lean4Lean Git checkout." >&2
  exit 2
fi
checkout=$(cd "$1" && pwd)
project=$PWD
checker=9e068dc21e6bebb8642e00c91305d03794355c46
python3 recheck.py --sources-only
lake build SEDC
temp=$(mktemp -d)
trap 'rm -rf -- "$temp"' EXIT
mkdir -p "$temp/tool" "$temp/entry/checks"
lake env lean -DwarningAsError=true -o "$temp/entry/checks/Audit.olean" checks/Audit.lean

# Keep the checker implementation at the pinned revision. Use the proof's versions of
# Lean and Batteries. The additional command calls the upstream replay function
# with the optional declaration argument and checks the resulting environment.
git -C "$checkout" archive "$checker" | tar xf - -C "$temp/tool"
(
  cd "$temp/tool"
  python3 - <<'PY'
from pathlib import Path
import json
for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
    f = Path(name)
    f.write_text(f.read_text().replace("v4.29.0", "v4.28.0"))
f = Path("lake-manifest.json")
m = json.loads(f.read_text())
if [p["name"] for p in m["packages"]] != ["batteries"]:
    raise SystemExit("Unexpected checker dependencies")
m["packages"][0]["rev"] = "495c008c3e3f4fb4256ff5582ddb3abf3198026f"
f.write_text(json.dumps(m, indent=1))
PY
  mkdir -p .lake/packages
  cp -a "$project/.lake/packages/batteries" .lake/packages/
  cat >> lakefile.toml <<'TOML'

[[lean_exe]]
name = "proofcheck"
root = "ProofCheck"
supportInterpreter = true
TOML
  sed '/^unsafe def main /,$d' Main.lean > ProofCheck.lean
  cat >> ProofCheck.lean <<'DRIVER'
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mod := `checks.Audit
  let theoremName := `SEDCAudit.vertex_lists
  let root := `SEDC.shortest_even_directed_cycle
  Lean.withImportModules #[mod] {} (trustLevel := 0) fun env => do
    let ctx : Context := {
      newConstants := env.constants.map₁
      verbose := "--verbose" ∈ args
      checkQuot := true }
    let (n, fresh) ← replay ctx (.empty mod) (some theoremName)
    for name in [root, theoremName, `WSlope.Global.canonical_centers,
        `UValueSearch.chooseSetting, `UCost.RCost.Protocol.execute] do
      let some (.thmInfo _) := fresh.find? name
        | throw <| IO.userError s!"Missing theorem: {name}"
      IO.println s!"Checked {name}"
    let expected := [`propext, `Classical.choice, `Quot.sound]
    let mut seen := []
    for (name, info) in fresh.constants.toList do
      if let .axiomInfo _ := info then
        unless expected.contains name do
          throw <| IO.userError s!"Unexpected axiom: {name}"
        seen := name :: seen
    for ax in expected do
      unless seen.contains ax do throw <| IO.userError s!"Missing axiom: {ax}"
    IO.println s!"Axioms: {seen}"
    IO.println s!"Lean4Lean checked {n} declarations starting from an empty kernel environment."
    return 0
DRIVER
  # This part is only for the second executable, the per-module command.
  # Apply the upstream fix for releasing compacted regions (9fc9c838).
  # Process the modules sequentially to bound the number of live environments.
  python3 - "$checkout" <<'PY'
from pathlib import Path
import subprocess as sp, sys
p = Path("Main.lean")
s = p.read_text()
fixed = sp.check_output(["git", "-C", sys.argv[1], "show",
    "9fc9c838a9656bf420bfc9f94a8f64330502bc95:Main.lean"], text=True)
replacement = fixed[fixed.index("  -- Project out the regions"):
                    fixed.index("  pure n\n\nunsafe def replayFromFresh")]
if "parts.map (·.2) |>.forM CompactedRegion.free" not in replacement:
    raise SystemExit("Unexpected region fix")
s = s.replace("  parts.forM fun (_, region) => region.free\n", replacement)
s = s.replace("if target.isPrefixOf m then", "if target == m then")
if "if target == m then" not in s:
    raise SystemExit("Cannot select individual modules")
p.write_text(s)
PY
  lake build proofcheck lean4lean
)
# The upstream command matches prefixes. Select exactly one module per process.
lake env python3 - "$temp/tool/.lake/build/bin/lean4lean" <<'PY'
from pathlib import Path
import re, subprocess as sp, sys
files = [*sorted(Path("SEDC").rglob("*.lean")), Path("SEDC.lean")]
total = 0
for f in files:
    name = ".".join(f.with_suffix("").parts)
    log = sp.check_output([sys.argv[1], "--verbose", name], text=True)
    if re.findall("^replaying (.+)$", log, re.M) != [name]:
        raise SystemExit("Unexpected module selection for " + name)
    if name == "SEDC" and "adding thmDecl SEDC.shortest_even_directed_cycle" not in log:
        raise SystemExit("The replay omitted the main theorem")
    count = int(re.search(r"^checked ([0-9]+) declarations$", log, re.M)[1])
    if count == 0:
        raise SystemExit("No declarations in " + name)
    print("Replayed", name, count, flush=True)
    total += count
print("Local Lean4Lean replay:", len(files), "modules,", total, "declarations.")
PY
lake env bash -c 'export LEAN_PATH="$1/entry:$LEAN_PATH"; exec "$1/tool/.lake/build/bin/proofcheck"' _ "$temp"
