#!/usr/bin/env python3
"""Check every Lean input against the digest printed in the paper."""
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parents[1]
listed = root / "PROOF-SHA256SUMS"
expected = "018ac108ef0e1eb86680da100941389fb74af2667ceaf81a3d1070a0be084bf0"
manifest = sha256(listed.read_bytes()).hexdigest()
if manifest != expected:
    raise SystemExit("Unexpected proof manifest. Compare with the digest in the manuscript.")
names = {"Delta.lean", "lean-toolchain", "lake-manifest.json", "lakefile.toml",
         "Audit.lean", "Regression.lean"}
names.update(p.relative_to(root).as_posix() for p in (root / "Delta").rglob("*.lean"))
seen = set()
for line in listed.read_text(encoding="utf-8").splitlines():
    digest, name = line.split("  ", 1)
    if name not in names or name in seen:
        raise SystemExit(f"Unexpected entry {name}")
    seen.add(name)
    if sha256((root / name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Source mismatch in {name}")
if seen != names:
    raise SystemExit(f"Missing files in the manifest: {sorted(names - seen)}")
print(f"Checked {len(seen)} inputs. Manifest SHA-256 {manifest}.")
