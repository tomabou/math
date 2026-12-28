"""Verify the pinned source inventory, full Lean build, theorem, audit and tests."""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

from roots import modules, named_sources, project_imports, read_imports, roots

MANIFEST = Path("sources.sha256")
TOOLCHAIN = "leanprover/lean4:v4.34.1"
LEAN_REV = "5045d0056413266e57c625dcd7c365b10e377c52"
PINS = {
    "mathlib": (
        "https://github.com/leanprover-community/mathlib4.git",
        "d13f23b723b8a846827a245b89c10fc7d3f11612",
    ),
    "unweighted-linear-matroid-parity": (
        "https://github.com/tomabou/linear_matroid_parity_nr32.git",
        "e239aabf281d5200566e0c545d35a6824c868acb",
    ),
}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(message)


def source_paths() -> list[Path]:
    files = {
        Path(p)
        for p in (
            "GMP.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
            "replay.sh", "scripts/Audit.lean", "scripts/Replay.lean",
            "scripts/Statement.lean", "scripts/tests.py", "scripts/roots.py",
            "scripts/verify.py", "scripts/Explore.lean", "scripts/Reach.lean",
            "scripts/Exclusions.lean", "examples/Paper.lean",
            "examples/Reference.lean", "examples/compare.py", "examples/two_updates.py",
            "examples/Screen.lean", "examples/screen_reference.py", "examples/compare_screen.py",
            "examples/Certified.lean", "examples/compare_certified.py", "examples/crossed.py",
            "examples/restart.py", "examples/Simplified.lean", "examples/compare_simplified.py",
        )
    }
    for base in map(Path, ("GMP", "Tests", "scripts", "examples")):
        require(base.is_dir() and not base.is_symlink(), f"Missing directory: {base}")
        for p in base.rglob("*"):
            require(not p.is_symlink(), f"Unexpected symbolic link: {p}")
            if p.suffix == ".lean" or (base.name in {"scripts", "examples"} and p.suffix in {".py", ".sh"}):
                files.add(p)
    for p in files:
        require(p.is_file() and not p.is_symlink(), f"Missing regular file: {p}")
    require(bool(named_sources(Path("Tests"))), "Empty test directory")
    return sorted(files)


def fingerprint() -> str:
    return "".join(
        f"{sha256(p.read_bytes()).hexdigest()}  {p.as_posix()}\n" for p in source_paths()
    )


def check_record(record: str) -> None:
    require(MANIFEST.is_file() and not MANIFEST.is_symlink(), f"Missing {MANIFEST}")
    actual = MANIFEST.read_text("utf-8")
    if actual != record:
        diff = sorted(set(actual.splitlines()) ^ set(record.splitlines()))
        for line in diff[:20]:
            print(line, file=sys.stderr)
        raise SystemExit("Source inventory mismatch. Check the files before proceeding.")


def read_manifest() -> dict[str, str]:
    require(Path("lean-toolchain").read_text("utf-8").strip() == TOOLCHAIN,
            "Wrong Lean toolchain")
    package = tomllib.loads(Path("lakefile.toml").read_text("utf-8"))
    direct = {p["name"]: (p["git"], p["rev"]) for p in package["require"]}
    require(direct == PINS, "Unexpected direct dependencies")
    manifest = json.loads(Path("lake-manifest.json").read_text("utf-8"))
    require(manifest["packagesDir"] == ".lake/packages", "Unexpected package directory")
    pins = {}
    for p in manifest["packages"]:
        name = p["name"].strip("«»")
        require(re.fullmatch(r"[\w-]+", name) is not None and name not in pins,
                f"Invalid or duplicate package name: {name}")
        require(p["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", p["rev"]) is not None,
                f"Unpinned dependency: {name}")
        if name in PINS:
            require((p["url"], p["rev"]) == PINS[name], f"Wrong revision for {name}")
        pins[name] = p["rev"]
    require(PINS.keys() <= pins.keys(), "Incomplete dependency lockfile")
    return pins


def check_toolchain() -> None:
    # An elan override or custom PATH can supersede the lean-toolchain file.
    version = TOOLCHAIN.split(":v")[1]
    expected = f"Lake version 5.0.0-src+{LEAN_REV[:7]} (Lean version {version})"
    lake = subprocess.check_output(["lake", "--version"], encoding="utf-8").strip()
    print(lake, flush=True)
    require(lake == expected, f"Expected {expected}. Check PATH and elan overrides.")
    print("+ lake env lean --version", flush=True)
    lean = subprocess.check_output(["lake", "env", "lean", "--version"], encoding="utf-8")
    print(lean.rstrip(), flush=True)
    require(any(row.startswith(f"Lean (version {version}, ") and f", commit {LEAN_REV}," in row
                for row in lean.splitlines()),
            f"Expected Lean {version} at {LEAN_REV}. Check the active Lake environment.")


def check_checkouts(pins: dict[str, str]) -> None:
    for name, revision in sorted(pins.items()):
        git = ["git", "-C", str(Path(".lake/packages") / name)]
        tip = subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip()
        require(tip == revision, f"Wrong Git checkout: {name}")
        changes = subprocess.check_output(git + ["status", "--porcelain"], text=True)
        require(not changes, f"Modified dependency: {name}\n{changes[:400]}")


def cache_roots() -> list[str]:
    ump = Path(".lake/packages/unweighted-linear-matroid-parity")
    roots = set()
    for base in [Path("GMP"), Path("Tests"), Path("scripts"), Path("examples"), ump / "UMP", ump / "OAI"]:
        for p in base.rglob("*.lean"):
            roots.update(m for m in read_imports(p) if m.startswith("Mathlib."))
    require(bool(roots), "No direct mathlib module imports found")
    return sorted(roots)


def run(*cmd: str) -> None:
    print("+", *cmd, flush=True)
    subprocess.run(cmd, check=True)


def audit(expected: set[str]) -> None:
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "scripts/Audit.lean"]
    print("+", *cmd, flush=True)
    result = subprocess.run(
        cmd, text=True, encoding="utf-8",
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    checked: set[str] = set()
    declarations = theorems = 0
    for line in result.stdout.splitlines():
        row = re.fullmatch(r"GMP-AUDIT (\S+) (\d+) (\d+)", line)
        if row is None:
            print(line, flush=True)
            continue
        name, count, proofs = row.groups()
        require(name not in checked, f"Duplicate module: {name}")
        checked.add(name)
        declarations += int(count)
        theorems += int(proofs)
    result.check_returncode()
    require(checked == expected,
            f"Import coverage differs. Missing {sorted(expected-checked)}, "
            f"extra {sorted(checked-expected)}")
    print(f"Audited {len(checked)} local modules, {declarations} declaration entries, "
          f"{theorems} theorem entries.", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--record", action="store_true", help="write source hashes only")
    modes.add_argument("--check-files", action="store_true", help="check source files only")
    modes.add_argument("--fresh", "--release", action="store_true",
                       help="replay the full import closure in an empty kernel")
    parser.add_argument("--no-cache", action="store_true",
                        help="skip the optional mathlib cache download")
    args = parser.parse_args()
    if args.no_cache and (args.record or args.check_files):
        parser.error("--no-cache requires a verification build")
    record = fingerprint()
    pins = read_manifest()
    files = modules()
    imports = project_imports(Path("GMP.lean"))
    missing = set(roots(files)) - imports
    require(not missing, f"Missing root imports: {sorted(missing)}")
    require(imports <= files.keys(), f"Unknown root imports: {sorted(imports - files.keys())}")
    if args.record:
        require(not MANIFEST.is_symlink(), f"Unexpected symbolic link: {MANIFEST}")
        MANIFEST.write_text(record, encoding="utf-8")
        print(f"Recorded {len(record.splitlines())} files. No proof check ran.")
        return
    check_record(record)
    print(f"Source inventory matched {len(record.splitlines())} files.", flush=True)
    if args.check_files:
        print("File check completed. No proof check ran.")
        return
    check_toolchain()
    check_checkouts(pins)
    if not args.no_cache:
        run("lake", "exe", "cache", "get", *cache_roots())
    run("lake", "build", "GMP")
    audit(set(files) | {"GMP"})
    run("lake", "env", "lean", "-DwarningAsError=true", "scripts/Statement.lean")
    run("lake", "env", "python3", "-B", "scripts/tests.py")
    run("lake", "env", "lean", "-DwarningAsError=true", "scripts/Explore.lean")
    run("lake", "env", "lean", "-DwarningAsError=true", "scripts/Reach.lean")
    run("lake", "env", "lean", "-DwarningAsError=true", "--run", "scripts/Exclusions.lean")
    run("lake", "env", "lean", "-DwarningAsError=true", "examples/Reference.lean")
    run("lake", "env", "lean", "-DwarningAsError=true", "--run", "examples/Paper.lean")
    run("lake", "env", "lean", "-DwarningAsError=true", "--run", "examples/Screen.lean")
    run("lake", "env", "python3", "-B", "examples/compare_screen.py")
    run("lake", "env", "lean", "-DwarningAsError=true", "--run", "examples/Certified.lean")
    run("lake", "env", "python3", "-B", "examples/compare_certified.py")
    run("lake", "env", "lean", "-DwarningAsError=true", "--run", "examples/Simplified.lean")
    run("lake", "env", "python3", "-B", "examples/compare_simplified.py", "--compare")
    run("python3", "-B", "examples/crossed.py")
    run("python3", "-B", "examples/two_updates.py")
    run("python3", "-B", "examples/restart.py")
    if args.fresh:
        run("lake", "env", "leanchecker", "-v", "--fresh", "GMP")
    else:
        run("lake", "env", "lean", "-DwarningAsError=true", "--run", "scripts/Replay.lean")
    # A long run must still describe the same sources recorded at startup.
    require(fingerprint() == record, "Sources changed during verification. Start a new run.")
    check_record(record)
    check_checkouts(pins)
    print("Build, audit, statement, tests, examples and kernel replay passed.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        raise SystemExit(f"Command failed with exit status {exc.returncode}") from exc
