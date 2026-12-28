"""Prepare missing Lake dependencies at the release commits with shallow Git fetches."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


def pins(root: Path) -> list[tuple[str, str, str]]:
    lock = json.loads((root / "lake-manifest.json").read_text("utf-8"))
    result = []
    for item in lock["packages"]:
        name, url, rev = item["name"].strip("«»"), item["url"], item["rev"]
        if (
            item["type"] != "git"
            or item.get("subDir") is not None
            or not re.fullmatch(r"[A-Za-z0-9_-]+", name)
            or not re.fullmatch(r"https://github\.com/[A-Za-z0-9_-]+/[A-Za-z0-9_-]+(?:\.git)?", url)
            or not re.fullmatch(r"[a-f0-9]{40}", rev)
        ):
            raise SystemExit(f"Unexpected release dependency {name!r}")
        result.append((name, url, rev))
    return result


def validate(repo: Path, url: str, rev: str) -> None:
    if repo.is_symlink() or not repo.is_dir() or not (repo / ".git").is_dir():
        raise SystemExit(f"Expected an ordinary Git checkout at {repo}")
    git = ["git", "--no-optional-locks", "-C", str(repo)]
    origin = subprocess.check_output(git + ["remote", "get-url", "origin"], text=True).strip()
    tip = subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip()
    dirty = subprocess.check_output(git + ["status", "--porcelain"])
    if origin != url or tip != rev or dirty:
        raise SystemExit(f"Existing checkout at {repo} differs from the lockfile. Left unchanged.")


def prepare(packages: Path, name: str, url: str, rev: str) -> None:
    dest = packages / name
    if dest.exists() or dest.is_symlink():
        validate(dest, url, rev)
        print(f"Found {name} at {rev}", flush=True)
        return
    print(f"Fetching {name} at {rev}", flush=True)
    with TemporaryDirectory(prefix=".pin-", dir=packages) as scratch:
        repo = Path(scratch) / "checkout"
        repo.mkdir()
        git = ["git", "-C", str(repo)]
        subprocess.run(git + ["init", "--quiet"], check=True)
        subprocess.run(git + ["remote", "add", "origin", url], check=True)
        subprocess.run(git + ["fetch", "--quiet", "--no-tags", "--depth=1", "origin", rev], check=True)
        subprocess.run(git + ["checkout", "--quiet", "--detach", rev, "--"], check=True)
        validate(repo, url, rev)
        if dest.exists() or dest.is_symlink():
            raise SystemExit(f"A concurrent process created {dest}. Left unchanged.")
        repo.rename(dest)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", action="store_true", help="print the pins and exit without fetching")
    args = parser.parse_args()
    root = Path.cwd()
    subprocess.run([sys.executable, "-B", "scripts/verify.py", "--check-files"], check=True)
    plan = pins(root)
    if args.plan:
        for row in plan:
            print(*row)
        return
    packages = root / ".lake" / "packages"
    if packages.parent.is_symlink() or packages.is_symlink():
        raise SystemExit("For the shallow bootstrap, use a fresh local checkout with ordinary directories.")
    packages.mkdir(parents=True, exist_ok=True)
    for row in plan:
        prepare(packages, *row)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        raise SystemExit(f"Command failed with exit status {error.returncode}") from error
