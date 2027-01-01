#!/usr/bin/env python3
"""Package the audited export for standalone replay using only the Lean toolchain."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "build" / "export"
REF = ROOT / "verification"
DEST = ROOT / "dist" / "delta-lean-kernel.zip"


def digest(path):
    h = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(2**20), b""):
            h.update(chunk)
    return h.hexdigest()


def entry(name):
    info = ZipInfo(f"delta-lean-kernel/{name}", (2026, 12, 26, 0, 0, 0))
    info.create_system = 3
    info.external_attr = 0o100644 << 16
    info.compress_type = ZIP_DEFLATED
    return info


def main():
    subprocess.run([sys.executable, "scripts/check-source.py"], cwd=ROOT, check=True)
    files = {"README.md": REF / "proof-replay.md", "axioms.txt": REF / "axioms.txt"}
    for name in ["targets.txt", "declarations.csv", "replay.txt"]:
        path = OUT / name
        if not path.is_file() or path.read_bytes() != (REF / name).read_bytes():
            raise SystemExit(f"Expected the reference {name}. Run scripts/export.py --check all first.")
        files[name] = path
    expected = (REF / "replay.txt").read_text(encoding="utf-8").splitlines()[0].split()[-1]
    proof = OUT / "verified.ndjson"
    if digest(proof) != expected:
        raise SystemExit("Unexpected proof digest.")
    files.update({"verified.ndjson": proof, "nanoda.json": OUT / "nanoda.json"})
    for name in ["lean-toolchain", "lake-manifest.json", "PROOF-SHA256SUMS"]:
        files[name] = ROOT / name
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
    for name in ["LICENSE", "LICENSES"]:
        files[f"licenses/lean4/{name}"] = prefix / name
    lake = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    for pkg in lake["packages"]:
        name = pkg["name"]
        root = ROOT / ".lake" / "packages" / name
        rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
        if rev != pkg["rev"]:
            raise SystemExit(f"Dependency revision differs for {name}.")
        files[f"licenses/{name}/LICENSE"] = root / "LICENSE"
    DEST.parent.mkdir(exist_ok=True)
    tmp = DEST.with_suffix(".zip.tmp")
    checks = []
    with ZipFile(tmp, "w", compression=ZIP_DEFLATED) as z:
        for name, path in sorted(files.items()):
            h = sha256()
            with path.open("rb") as src, z.open(entry(name), "w") as out:
                for chunk in iter(lambda: src.read(2**20), b""):
                    h.update(chunk)
                    out.write(chunk)
            if name == "verified.ndjson" and h.hexdigest() != expected:
                raise SystemExit("The proof changed during packaging.")
            checks.append(f"{h.hexdigest()}  {name}\n")
        z.writestr(entry("SHA256SUMS"), "".join(checks).encode())
    with ZipFile(tmp) as z:
        bad = z.testzip()
        if bad:
            raise SystemExit(f"Failed CRC check for {bad}")
    tmp.replace(DEST)
    print(digest(DEST), DEST.relative_to(ROOT))


if __name__ == "__main__":
    main()
