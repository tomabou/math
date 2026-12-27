"""Check the distributed sources, the earlier inventory and the local import graph."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
ORIGINAL = "321b18446e2799ac819471abb7b856725adcde010242ad5ed735ec35219334b3"
LOCAL = re.compile(r"^(?:public )?import ((?:OAI|WLMI)(?:\.\w+)+)\s*$", re.M)


# Files of the original 532-file release deliberately modified in v2.
# All other original files are compared directly with the archived hashes.
REVISED = {
    "Audit.lean", "GUIDE.md", "WLMI.lean", "lakefile.toml",
    "WLMI/Blocking/EpochPhase.lean",
    "WLMI/Blocking/PanelExecuted.lean",
    "WLMI/Blocking/PanelSpace.lean",
    "WLMI/Circuits/AuditMatrix.lean",
    "WLMI/Circuits/AuditValid.lean",
    "WLMI/Circuits/BandWord.lean",
    "WLMI/Circuits/CapsuleBound.lean",
    "WLMI/Circuits/Coefficients.lean",
    "WLMI/Circuits/GenAggregate.lean",
    "WLMI/Circuits/GenLoop.lean",
    "WLMI/Circuits/LocalChange.lean",
    "WLMI/Products/PriceScaling.lean",
    "WLMI/Tensors/Mix.lean",
    "WLMI/Tensors/ProductInterface.lean",
    "WLMI/Extension/GuideGates.lean",
    "WLMI/Extension/RollTrial.lean",
    "WLMI/Generator/Basic/StageCells.lean",
    "WLMI/Generator/Basic/StageNode.lean",
    "WLMI/Generator/Linear/StageAssembly.lean",
    "WLMI/Generator/Linear/StageHalves.lean",
    "WLMI/Generator/Search/StagePress.lean",
    "WLMI/Generator/SetupCode.lean",
    "WLMI/Generator/SetupStart.lean",
    "WLMI/Generator/StageDimensions.lean",
    "WLMI/Generator/StageOuter.lean",
    "WLMI/Generator/StageSizes.lean",
    "WLMI/Generator/StageTrials.lean",
    "WLMI/Generator/Weights/StageOutliers.lean",
    "WLMI/Prepared.lean",
    "WLMI/Recursion/SkinTools.lean",
    "WLMI/Weights/LiftCall.lean",
    "WLMI/Uniformity/TwinGuides.lean",
    "WLMI/Uniformity/TwinPress.lean",
}
ADDED = {
    "README.ja.md", "docs/verified.sha256", "replay.sh", "scripts/check.py",
    "tests/EdgeCases.lean", "tests/RationalCases.lean",
    "WLMI/Extension/AllTapes.lean", "WLMI/Extension/BinaryWords.lean",
    "WLMI/Extension/Coordinates.lean", "WLMI/Extension/Eisenstein.lean",
    "WLMI/Extension/Products.lean", "WLMI/Extension/Rational.lean",
    "WLMI/Extension/Seal.lean", "WLMI/Extension/Separation.lean",
}
NEW_DIRECTORIES = {
    "BodyHeight", "ColorHeight", "FieldHeight", "FormulaBits", "Height", "History", "NumberHeight", "PivotBits", "ProductBits",
    "SetupHeight", "ThreadBits", "WeightBits", "WideBits",
}


def additions():
    return ADDED | {
        p.relative_to(ROOT).as_posix()
        for folder in NEW_DIRECTORIES
        for p in (ROOT / "WLMI" / folder).rglob("*.lean")
    }


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def inventory(path):
    result = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        h, name = line.split("  ", 1)
        require(re.fullmatch(r"[0-9a-f]{64}", h), f"Bad digest in {path.name}")
        require(name == Path(name).as_posix() and ".." not in Path(name).parts
                and not Path(name).is_absolute() and name not in result,
                f"Invalid or repeated path in {path.name}: {name}")
        result[name] = h
    return result


def check_sources():
    previous = ROOT / "docs" / "verified.sha256"
    require(digest(previous) == ORIGINAL, "Original inventory has changed")
    original = inventory(previous)
    original.pop("README.md")  # Both public READMEs are edited for this repository.
    files = inventory(ROOT / "SHA256SUMS")
    extra = additions()
    require(REVISED <= set(original) and not extra.intersection(original),
            "Bad list of version 2 revisions")
    expected = set(original) | extra
    require(set(files) == expected,
            f"Unexpected release inventory: {sorted(set(files) ^ expected)}")
    changed = {name for name, h in original.items() if files[name] != h}
    require(changed == REVISED, f"Unexpected revisions: {sorted(changed ^ REVISED)}")
    for name, h in files.items():
        path = ROOT / name
        require(path.is_file() and path.resolve() == path and digest(path) == h,
                f"Missing, linked or changed file: {name}")


    entry = ROOT / "WLMI.lean"
    sources = {entry}
    for library in ("OAI", "WLMI"):
        sources.update((ROOT / library).rglob("*.lean"))
    seen, pending = set(), [entry]
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        require(path in sources, f"Missing local import: {path}")
        require(path.relative_to(ROOT).as_posix() in files, f"Unlisted source: {path}")
        for module in LOCAL.findall(path.read_text(encoding="utf-8")):
            pending.append((ROOT / module.replace(".", "/")).with_suffix(".lean"))
    require(seen == sources, f"Unreachable Lean sources: {sorted(sources - seen)}")
    print(f"Compared with version 1. Revised {len(changed)} files and added {len(extra)}.")
    print(f"Checked {len(files)} files and {len(seen)} local modules reachable from WLMI.")


def check_dependencies():
    toolchain = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True)
    require(f"version {toolchain}," in version, f"Expected Lean {toolchain}, saw {version!r}")
    lock = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    for package in lock["packages"]:
        folder = ROOT / lock["packagesDir"] / package["name"]
        git = ["git", "-C", str(folder)]
        head = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
        require(head == package["rev"], f"Unexpected revision: {folder}")
        changes = subprocess.check_output(
            [*git, "status", "--porcelain", "--untracked-files=no"], text=True)
        require(not changes, f"Tracked changes in dependency: {folder}")
    print(f"Checked Lean {toolchain} and {len(lock['packages'])} pinned Git dependencies.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--dependencies"]:
        check_dependencies()
    elif len(sys.argv) == 1:
        check_sources()
    else:
        raise SystemExit("Usage: python3 scripts/check.py [--dependencies]")
