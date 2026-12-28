"""Check every Lean test in a separate process and reuse checked prerequisites."""

from graphlib import TopologicalSorter
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from roots import named_sources, read_imports


def run_tests() -> None:
    files = named_sources(Path("Tests"))
    if not files:
        raise SystemExit("No Lean tests in Tests/")
    deps = {
        name: sorted(m for m in read_imports(path) if m.startswith("Tests."))
        for name, path in files.items()
    }
    imported = set().union(*deps.values())
    if missing := imported - files.keys():
        raise SystemExit("Missing test modules: " + ", ".join(sorted(missing)))
    with TemporaryDirectory(prefix="gmp-tests-") as tmp:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [tmp, env.get("LEAN_PATH")]))
        for name in TopologicalSorter(deps).static_order():
            path = files[name]
            cmd = ["lean", "-DwarningAsError=true"]
            if name in imported:
                target = Path(tmp) / path.with_suffix(".olean")
                target.parent.mkdir(parents=True, exist_ok=True)
                cmd.extend(["-o", str(target)])
            print(f"Testing {path}", flush=True)
            result = subprocess.run(
                [*cmd, str(path)],
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                encoding="utf-8",
            )
            if result.returncode:
                print(result.stdout, flush=True)
                raise SystemExit(f"Test failed in {path}")
    print(f"Passed {len(files)} Lean test modules.")


if __name__ == "__main__":
    run_tests()
