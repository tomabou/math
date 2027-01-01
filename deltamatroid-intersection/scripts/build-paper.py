#!/usr/bin/env python3
"""Build the English preprint from only the TeX file in the submission archive."""
import argparse
from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / "paper" / "main.tex"
PDF = ROOT / "paper" / "main.pdf"
DIST = ROOT / "dist"
ARCHIVE = DIST / "hexagon-source.zip"
RESULT = DIST / "deltamatroid-intersection.pdf"


def make_archive():
    data = TEX.read_bytes()
    info = ZipInfo("main.tex", (2026, 12, 26, 0, 0, 0))
    info.create_system = 3
    info.external_attr = 0o100644 << 16
    with ZipFile(ARCHIVE, "w") as z:
        z.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    size = ARCHIVE.stat().st_size
    if size > 100 * 2**20 or size + len(data) > 250 * 2**20:
        raise SystemExit("Source archive exceeds the stated deposit limits.")


def build(work):
    with ZipFile(ARCHIVE) as z:
        if z.namelist() != ["main.tex"] or z.read("main.tex") != TEX.read_bytes():
            raise SystemExit("The source archive does not match the manuscript.")
        z.extract("main.tex", work)
    env = os.environ.copy()
    env.pop("TEXINPUTS", None)
    env["SOURCE_DATE_EPOCH"] = "1798243200"
    env["TZ"] = "UTC"
    args = ["pdflatex", "-halt-on-error", "-file-line-error",
            "-interaction=nonstopmode", "-no-shell-escape", "main.tex"]
    for stage in range(1, 4):
        proc = subprocess.run(args, cwd=work, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        if proc.returncode:
            print(proc.stdout.decode(errors="replace")[-4000:], file=sys.stderr)
            raise SystemExit(f"pdfLaTeX failed on pass {stage}.")
    log = (work / "main.log").read_text(errors="replace")
    errors = [line for line in log.splitlines() if re.search(
        r"(?:LaTeX(?: Font)? Warning|Overfull |Underfull |Missing character:|"
        r"^Package (?!epstopdf )\S+ Warning|^! )", line)]
    if errors:
        raise SystemExit("Unresolved typesetting issues:\n" + "\n".join(errors[:15]))
    pdf = work / "main.pdf"
    if not pdf.read_bytes().startswith(b"%PDF"):
        raise SystemExit("Invalid output.")
    print(next(s for s in log.splitlines() if s.startswith("Output written on ")))
    if shutil.which("pdffonts"):
        report = subprocess.check_output(["pdffonts", str(pdf)], text=True)
        lines = report.splitlines()
        col = lines[0].index("emb ")
        if len(lines) < 3 or any(line[col:col + 3] != "yes" for line in lines[2:]):
            raise SystemExit("Expected every font to be embedded.")
        print(f"All {len(lines)-2} fonts embedded.")
    shutil.copyfile(pdf, RESULT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--update", action="store_true", help="Also refresh the tracked paper/main.pdf.")
    mode.add_argument("--compare", action="store_true", help="Require byte identity with paper/main.pdf.")
    opts = parser.parse_args()
    if not shutil.which("pdflatex"):
        raise SystemExit("Install pdfLaTeX and the packages listed in paper/README.md.")
    DIST.mkdir(exist_ok=True)
    make_archive()
    with TemporaryDirectory(prefix="delta-paper-") as directory:
        build(Path(directory))
    if opts.update:
        shutil.copyfile(RESULT, PDF)
    if opts.compare and RESULT.read_bytes() != PDF.read_bytes():
        raise SystemExit("PDF bytes differ. Check the TeX distribution, font versions and source.")
    for f in [ARCHIVE, RESULT]:
        print(sha256(f.read_bytes()).hexdigest(), f.relative_to(ROOT))


if __name__ == "__main__":
    main()
