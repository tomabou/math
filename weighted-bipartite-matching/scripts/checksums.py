#!/usr/bin/env python3
"""Write a manifest to standard output using the current tracked working tree."""
import argparse
import hashlib
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CONFIG = {"lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.sh"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scope", choices=("proof", "release"))
    args = parser.parse_args()
    names = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
    for name in sorted(set(names.decode("utf-8").strip("\0").split("\0"))):
        if not name or name == "SHA256SUMS":
            continue
        if args.scope == "proof" and not (name.endswith(".lean") or name in CONFIG):
            continue
        if any(ch in name for ch in ("\n", "\r", "\\")):
            raise ValueError(f"Unsupported checksum path {name!r}")
        digest = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        print(f"{digest}  {name}")


if __name__ == "__main__":
    main()
