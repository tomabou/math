#!/usr/bin/env python3
"""Export the audited declarations from a built library. Replay them if requested."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = ("propext", "Classical.choice", "Quot.sound")
FILE = "verified.ndjson"
CHECKS = [
    ("leanchecker", "--from-export", FILE),
    ("leanchecker-paranoid", "--from-export", FILE),
    ("nanoda_bin", "nanoda.json"),
    ("con-leche", FILE),
    ("con-ron", FILE),
    ("lean4lean", "--import", FILE),
]


def inspect(out, targets):
    # Lean 4.37.1 export format. Check target presence separately from replay:
    # kernel acceptance alone does not establish that a particular name was exported.
    names = {0: ""}
    found = {}
    axioms = set()
    digest = hashlib.sha256()
    with (out / FILE).open("rb") as stream:
        for line_no, line in enumerate(stream, 1):
            digest.update(line)
            if line.startswith(b'{"in":'):
                entry = json.loads(line)
                part = entry.get("str", entry.get("num"))
                prefix = names[part["pre"]]
                label = str(part.get("str", part.get("num")))
                names[entry["in"]] = (prefix + "." if prefix else "") + label
            elif line.startswith(b'{"thm":'):
                thm = json.loads(line)["thm"]
                name = names[thm["name"]]
                if name in targets:
                    if name in found:
                        raise ValueError(f"Duplicate theorem {name}")
                    found[name] = (line_no, thm["type"], thm["value"])
            elif line.startswith(b'{"axiom":'):
                ax = json.loads(line)["axiom"]
                name = names[ax["name"]]
                if ax["isUnsafe"] or name not in ALLOWED:
                    raise ValueError(f"Unexpected axiom {name}")
                axioms.add(name)
    if set(found) != set(targets):
        raise ValueError(f"Missing exported theorems {set(targets) - set(found)}")
    manifest = ["Name,Line,Type,Proof"]
    manifest += [f"{n},{i},{t},{v}" for n, (i, t, v) in sorted(found.items())]
    (out / "declarations.csv").write_text("\n".join(manifest) + "\n", encoding="utf-8")
    return [f"Export SHA-256 {digest.hexdigest()}", f"Selected theorems {len(found)}",
            "Axioms " + ", ".join(sorted(axioms))]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", choices=("all", "default", "none"), default="default")
    args = cli.parse_args()
    os.chdir(ROOT)
    os.environ.pop("LEAN_PATH", None)
    os.environ.pop("LEAN_SRC_PATH", None)
    out = ROOT / "build" / "export"
    out.mkdir(parents=True, exist_ok=True)
    (out / "replay.txt").write_text("Incomplete\n", encoding="utf-8")
    subprocess.run([sys.executable, "scripts/check-source.py"], check=True)
    subprocess.run(["lake", "--wfail", "build", "Delta"], check=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "Audit.lean"], check=True)
    targets = [line.split()[2] for line in (ROOT / "Audit.lean").read_text(encoding="utf-8").splitlines()
               if line.startswith("#print axioms ")]
    if len(targets) != 19 or len(set(targets)) != 19:
        raise ValueError("The audited target list has changed")
    (out / "targets.txt").write_text("\n".join(targets) + "\n", encoding="utf-8")
    bin_dir = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    with (out / FILE).open("wb") as dest:
        subprocess.run(["lake", "env", "leanexport", "Delta", "--", *targets],
                       stdout=dest, check=True)
    summary = inspect(out, targets)
    config = {"use_stdin": False, "export_file_path": FILE, "permitted_axioms": ALLOWED,
              "unpermitted_axiom_hard_error": True, "num_threads": 4,
              "nat_extension": True, "string_extension": True}
    (out / "nanoda.json").write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
    print("\n".join(summary), flush=True)
    checks = {"all": CHECKS, "default": CHECKS[:1], "none": []}[args.check]
    for name, *command in checks:
        log = out / (name + ".log")
        print(f"Checking with {name}.", flush=True)
        with log.open("wb") as f:
            proc = subprocess.run([str(bin_dir / name), *command], cwd=out,
                                  stdout=f, stderr=subprocess.STDOUT)
        if proc.returncode:
            raise SystemExit(f"{name} failed with exit {proc.returncode}. Inspect {log}.")
        summary.append(f"{name} exit 0")
    if not checks:
        summary.append("No replay requested.")
    (out / "replay.txt").write_text("\n".join(summary) + "\n", encoding="utf-8")
    print(f"Results written to {out}.")


if __name__ == "__main__":
    main()
