# Additional checks for readers of the proof

The [main verification](Verification.md) covers the library imported by
`GMP.lean`. We also examined the auxiliary proofs in `Tests` and rebuilt
the imported part of the linear matroid parity project. Both checks used
the release with proof inventory `6a15e24125ff52d5031b32ebfdb5b11707b8070a7d39a5c9262b09a7a6452897`. To repeat them, first follow
the [build instructions](../VERIFICATION.md) at the project root.

## Proofs used in examples

The [paper index](PaperIndex.md) marks 14 declarations as **Test**.
They occur in [supplementary files](../Tests/) outside the imports of
[the main theorem](../GMP.lean). The [regular verification](../VERIFICATION.md)
elaborates the tests. This additional run compiled all 172 files in
dependency order with warnings treated as errors. A temporary module
named `Tests` imported every one of them.

Both file checks matched all 3,457 entries in the [source inventory](../sources.sha256),
one before compilation and one after replay. The SHA-256 digest of the
inventory file was `6a15e24125ff52d5031b32ebfdb5b11707b8070a7d39a5c9262b09a7a6452897`.

### Audit of the supplementary modules

[Audit.lean](../scripts/Audit.lean) selected modules by their `Tests`
prefix, including the temporary import module. This selection includes
private and generated declarations even when their names begin with `GMP`.
The module list matched exactly. There were no locally declared axioms and
no axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`.
The audit also followed the direct references of additional bodies
when Lean retained a different module's declaration of the same name.

| Audit count | Result |
| --- | --- |
| Modules including the temporary import | 173 |
| Declaration entries | 5,540 |
| Theorem entries | 3,746 |
| Theorem entries after the first local occurrence of a name | 225 |
| Additional bodies structurally different from the first | 11 |
| Additional bodies still different up to alpha equivalence | 11 |

### Dependencies of the cited declarations

[Exclusions.lean](../scripts/Exclusions.lean) treated both `GMP` and
`Tests` modules as local. Together they supplied 3,432 modules,
86,158 entries and 84,731 distinct local names.
The exclusion list contained 0 unsafe and 293 partial local names.

**None of the 14 roots reached an unsafe or partial declaration.**
The walk followed types, stored bodies including proofs, mutual blocks
and recursor rules across imports. For a repeated name it examined the
imported binding and every local version. This check starts at the
listed roots only. Counts accumulate down the table, counting a shared
dependency once.

| Root in traversal order | All names reached | Local names reached |
| --- | --- | --- |
| [`GMP.CorrectionExample.discrepancy`](../Tests/Correction.lean#L308) | 554 | 101 |
| [`GMP.LocalWidth.installed`](../Tests/LocalWidth.lean#L130) | 19,729 | 1,483 |
| [`GMP.Days.Observed.sharp`](../Tests/Days.lean#L505) | 32,982 | 5,276 |
| [`GMP.LongRun.tight`](../Tests/LongRun.lean#L1292) | 107,127 | 56,578 |
| [`GMP.FourStars.CallPath`](../Tests/QuotaRun.lean#L173) | 107,151 | 56,602 |
| [`GMP.FourStars.exact_run`](../Tests/QuotaRun.lean#L196) | 107,250 | 56,697 |
| [`GMP.FourStars.tally`](../Tests/QuotaTally.lean#L45) | 107,294 | 56,741 |
| [`GMP.FourStars.synchronized`](../Tests/QuotaLedger.lean#L163) | 107,336 | 56,783 |
| [`GMP.Execution.Floor.stable`](../Tests/GuardCosts.lean#L184) | 107,586 | 57,032 |
| [`GMP.Sharp.tight`](../Tests/Sharp.lean#L70) | 107,945 | 57,346 |
| [`GMP.Crossed.one_crossing`](../Tests/Crossed.lean#L320) | 108,008 | 57,409 |
| [`GMP.Crossed.projection_matters`](../Tests/Crossed.lean#L357) | 108,037 | 57,438 |
| [`GMP.Search.City.Sequence.measured`](../Tests/CityProof.lean#L71) | 108,217 | 57,618 |
| [`GMP.Search.City.Sequence.stable`](../Tests/CityPrefix.lean#L73) | 108,229 | 57,626 |

### Supplementary kernel replay

[Replay.lean](../scripts/Replay.lean) read all 173 supplementary
modules from this run. Its starting environment contained 10,079 imported
modules, including the main `GMP` library and its dependencies.
No `Tests` module was in that environment. This is a replay by the
Lean kernel with an imported base. The [main verification](../VERIFICATION.md)
covers the library separately.

| Replay count | Result |
| --- | --- |
| Distinct names from the supplementary modules | 5,315 |
| Unsafe or partial names omitted by Lean replay | 33 |
| Remaining names already in the imported base | 239 |
| Remaining names new to that base | 5,043 |
| Entries displaced by another entry of the same name | 225 |
| Additional proof bodies checked under a fresh name | 464 |
| Additional bodies syntactically different from the retained proof | 28 |

Kernel replay completed. The additional check submits each displaced
theorem body and each eligible theorem already present in the base
under a fresh name in a temporary extension. Its reference proof can
differ from the first local proof used by the audit. These checks concern
stored declarations. They do not certify the Lean compiler or the native
execution of examples.

### Reproduction

Run this command from the package root after the [standard build](Reproduce.md).
It uses the existing build of `GMP` and writes supplementary objects
and adapted copies of the three scripts to a temporary directory.
The final line of a successful run reads
`Supplementary audit and replay completed.`

<details>
<summary>Complete command for the supplementary audit and replay</summary>

```sh
lake env python3 -IBu - <<'PY'
from graphlib import TopologicalSorter
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, os, re, subprocess, sys

sys.path.insert(0, str(Path("scripts").resolve()))
from roots import named_sources, read_imports

files = named_sources(Path("Tests"))
deps = {m: sorted(d for d in read_imports(p) if d.startswith("Tests."))
        for m, p in files.items()}
print("Inventory", hashlib.sha256(Path("sources.sha256").read_bytes()).hexdigest(), flush=True)
subprocess.run(["bash", "replay.sh", "--check-files"], check=True)
lean = ["lean", "-j1", "-DwarningAsError=true"]

retain = os.getenv("GMP_KEEP_OBJECTS") == "1" and sys.version_info >= (3, 12)
options = {"delete": False} if retain else {}
with TemporaryDirectory(prefix="proof-check-", **options) as t:
    out = Path(t).resolve()
    if retain:
        print("Retaining objects in", out, flush=True)
    (out / "Tests").mkdir()
    os.environ["LEAN_PATH"] = str(out) + os.pathsep + os.environ["LEAN_PATH"]
    for m in TopologicalSorter(deps).static_order():
        print("Checking", m, flush=True)
        subprocess.run([*lean, "-o", out / files[m].with_suffix(".olean"),
                        files[m]], check=True)
    imports = "".join(f"import {m}\n" for m in sorted(files))
    (out / "Tests.lean").write_text(imports)
    subprocess.run([*lean, "-o", "Tests.olean", "Tests.lean"], cwd=out, check=True)
    for name in ("Audit", "Replay"):
        script = Path("scripts", name + ".lean").read_text()
        script = script.replace('Name.mkSimple "GMP"', 'Name.mkSimple "Tests"')
        script = script.replace("import GMP\n", "import Tests\n")
        (out / (name + ".lean")).write_text(script)
    audit = subprocess.run([*lean, "Audit.lean"], cwd=out, check=True,
                           stdout=subprocess.PIPE, text=True)
    totals = {}
    for s in audit.stdout.splitlines():
        m = re.fullmatch(r"GMP-AUDIT (\S+) (\d+) (\d+)", s)
        if m:
            if m[1] in totals:
                raise SystemExit("Duplicate module " + m[1])
            totals[m[1]] = (int(m[2]), int(m[3]))
        else:
            print(s)
    if set(totals) != set(files) | {"Tests"}:
        raise SystemExit("Unexpected test import closure")
    print("Module counts", len(files), "test files and one import file.")
    print("Declaration and theorem entries", *map(sum, zip(*totals.values())), flush=True)
    roots = """
    GMP.CorrectionExample.discrepancy
    GMP.LocalWidth.installed
    GMP.Days.Observed.sharp
    GMP.LongRun.tight
    GMP.FourStars.CallPath
    GMP.FourStars.exact_run
    GMP.FourStars.tally
    GMP.FourStars.synchronized
    GMP.Execution.Floor.stable
    GMP.Sharp.tight
    GMP.Crossed.one_crossing
    GMP.Crossed.projection_matters
    GMP.Search.City.Sequence.measured
    GMP.Search.City.Sequence.stable
    """.split()
    extra = Path("scripts/Exclusions.lean").read_text()
    extra = extra.replace("module := `GMP", "module := `Tests")
    extra = extra.replace("unless (`GMP).isPrefixOf mod",
        "unless (`GMP).isPrefixOf mod || (`Tests).isPrefixOf mod")
    start = extra.index("#[", extra.index("private def roots")) + 2
    stop = extra.index("]", start)
    extra = extra[:start] + ", ".join("`" + n for n in roots) + extra[stop:]
    (out / "Exclusions.lean").write_text(extra)
    subprocess.run([*lean, "--run", "Exclusions.lean"], cwd=out, check=True)
    subprocess.run([*lean, "--run", "Replay.lean"], cwd=out, check=True)
subprocess.run(["bash", "replay.sh", "--check-files"], check=True)
print("Supplementary audit and replay completed.")
PY
```

</details>

## Sources of the imported linear matroid parity results

We rebuilt the part of Kazuki Matoya's
[linear matroid parity library](https://github.com/tomabou/linear_matroid_parity_nr32/tree/e239aabf281d5200566e0c545d35a6824c868acb)
imported by this project. Scanning `GMP.lean` and the sources under
`GMP/` gave 44 distinct direct imports from that package. Including
their dependencies gave **904 UMP and 189 OAI modules**. These names
agreed exactly with the UMP and OAI entries in Lake's import data
for `GMP`.

We checked the project's `sources.sha256` and the dependency's
`PROOF-SHA256SUMS`, the Lean toolchain and the pinned Git revisions.
The separate copy of the linear matroid parity package started with
no build directory. We disabled Lake's shared artifact cache and reused
the checkouts and builds of the nine dependencies, including mathlib.
All **1,093** freshly built `.olean` files matched the files used by
this project byte for byte.

This comparison tests whether compiling the imported sources reproduced
the objects used in the recorded run. The separate `--fresh` kernel
replay checks declarations in the import closure starting from an empty
kernel environment. Byte equality alone gives no proof of the declarations.

<details>
<summary>Repeat the source build and comparison on Linux</summary>

This optional second build runs on Linux. It creates symbolic links
and uses `cmp` from GNU Diffutils and `sha256sum` from GNU Coreutils.
The original UMP and OAI build occupied about 1.93 GiB. If `/tmp` is
small, first run `export TMPDIR=/path/to/scratch` with a writable directory
on a volume with at least 3 GiB free. Actual space requirements can vary.

After the main build, run this Bash block from the project root.
It reads Lake's `.lake/build/ir/GMP.setup.json` from that build.
If the file is missing, follow the clean build instructions in
[Reproduce.md](Reproduce.md) with `LAKE_ARTIFACT_CACHE=false`.
The block prints the temporary directory it leaves for inspection.

```bash
(
set -euo pipefail
tmp=$(mktemp -d)
tmp=$(cd "$tmp" && pwd -P)
printf 'Temporary directory %s\n' "$tmp"
pkg=.lake/packages/unweighted-linear-matroid-parity
rev=e239aabf281d5200566e0c545d35a6824c868acb
test "$(git -C "$pkg" rev-parse HEAD)" = "$rev"
sha256sum --quiet -c sources.sha256
git -C "$pkg" archive "$rev" | tar -xf - -C "$tmp"
cmp lean-toolchain "$tmp/lean-toolchain"
python3 -EBS - "$tmp" "$rev" > "$tmp/targets.txt" <<'PY'
import json, subprocess, sys
from pathlib import Path
from scripts.roots import read_imports

def pins(root):
    rows = json.loads((root / "lake-manifest.json").read_text())["packages"]
    return {r["name"].strip("«»"): r["rev"] for r in rows}

root, tmp = Path.cwd(), Path(sys.argv[1])
shared = pins(root)
assert shared.pop("unweighted-linear-matroid-parity") == sys.argv[2]
assert pins(tmp) == shared and len(shared) == 9
links = tmp / ".lake/packages"
links.mkdir(parents=True)
for name, rev in shared.items():
    p = root / ".lake/packages" / name
    cmd = ["git", "rev-parse", "HEAD"]
    assert subprocess.check_output(cmd, cwd=p, text=True).strip() == rev
    (links / name).symlink_to(p)
files = [Path("GMP.lean"), *Path("GMP").rglob("*.lean")]
direct = {n for f in files for n in read_imports(f) if n.startswith(("UMP.", "OAI."))}
assert len(direct) == 44
print(*sorted(direct), sep="\n")
PY
(
  cd "$tmp"
  printf '%s  PROOF-SHA256SUMS\n' \
    6fda4985399d9d887ea58df4b109d94c18dee051d7b639e0d4cddc7d64e1889b | sha256sum -c -
  sha256sum --quiet -c PROOF-SHA256SUMS
  mapfile -t targets < targets.txt
  test ! -e .lake/build
  LAKE_ARTIFACT_CACHE=false LEAN_NUM_THREADS=1 lake build "${targets[@]}"
)
python3 -I - "$tmp" "$pkg" > "$tmp/fresh-oleans.sha256" <<'PY'
import json, sys
from collections import Counter
from hashlib import sha256
from pathlib import Path

old = Path(sys.argv[2]) / ".lake/build/lib/lean"
new = Path(sys.argv[1]) / ".lake/build/lib/lean"
arts = json.loads(Path(".lake/build/ir/GMP.setup.json").read_text())["importArts"]
names = {n for n in arts if n.startswith(("UMP.", "OAI."))}
assert Counter(n.split(".")[0] for n in names) == {"UMP": 904, "OAI": 189}
assert names == {".".join(p.relative_to(new).with_suffix("").parts)
                 for p in new.rglob("*.olean")}
for name in sorted(names):
    rel = Path(*name.split(".")).with_suffix(".olean")
    assert (old / rel).samefile(arts[name][0][0])
    assert not (old / rel).samefile(new / rel)
    print(f"{sha256((new / rel).read_bytes()).hexdigest()}  {rel}")
PY
(cd "$pkg/.lake/build/lib/lean" && sha256sum --quiet -c "$tmp/fresh-oleans.sha256")
cd "$tmp"
printf '%s  fresh-oleans.sha256\n' 87fc53c54cc84db26e78a849875fc5bacdd9c164401d2f91af5c03cd059688d2 | sha256sum -c -
)
```

The first comparison of objects checks the new index against your local
build. The last command checks the index itself against the recorded Linux
run. The GNU checksum rows use relative paths sorted by dotted module
name. Binary output can depend on the build environment. If only the
last check fails, the two local builds still agree.

</details>
