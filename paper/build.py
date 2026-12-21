"""Build the paper in isolation and optionally package its pdfLaTeX sources."""

import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


HERE = Path(__file__).resolve().parent


def sources():
    """This paper uses direct inputs, inline references and a TikZ figure."""
    main = HERE / "main.tex"
    names = re.findall(r"^\\input\{([A-Za-z0-9-]+)\}", main.read_text(encoding="utf-8"), re.M)
    if not names or len(names) != len(set(names)):
        raise SystemExit("Check the section inputs in main.tex.")
    return [main] + [HERE / (name + ".tex") for name in names]


def build():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zip", metavar="FILE", type=Path,
                        help="write a flat source ZIP to a new file")
    args = parser.parse_args()
    if args.zip and (args.zip.exists() or args.zip.suffix.lower() != ".zip"):
        parser.error("Choose a new filename ending in .zip")
    files = sources()
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        for src in files:
            shutil.copyfile(src, work / src.name)
        for _ in range(3):
            proc = subprocess.run(
                ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                 "-halt-on-error", "-file-line-error", "main.tex"],
                cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, errors="replace",
            )
            if proc.returncode:
                raise SystemExit(proc.stdout[-3500:])
        log = (work / "main.log").read_text(encoding="utf-8", errors="replace")
        warnings = [s for s in log.splitlines() if any(word in s for word in
                    ("undefined references", "multiply defined", "Rerun to get", "Overfull"))]
        if warnings:
            raise SystemExit("\n".join(warnings))
        shutil.copyfile(work / "main.pdf", HERE / "main.pdf")
        print("Built", HERE / "main.pdf")
        if args.zip:
            with ZipFile(args.zip, "x") as archive:
                for src in files:
                    entry = ZipInfo(src.name)
                    entry.create_system = 3
                    entry.external_attr = 0o100644 << 16
                    archive.writestr(entry, (work / src.name).read_bytes(),
                                     compress_type=ZIP_DEFLATED, compresslevel=9)
            print(f"Wrote {len(files)} source files to {args.zip}")


if __name__ == "__main__":
    build()
