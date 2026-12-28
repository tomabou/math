"""Build the standalone paper and the single-source ZIP for Hexagon, offline."""

import argparse
import re
import shutil
import subprocess
import tempfile
import zipfile
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[1]
PAPER = PROJECT / "paper"
OUT = PROJECT / "build" / "paper"

# Fail if references still need a pass or if a missing glyph changes the text.
ISSUE = re.compile(
    r"^!|^Missing character:|^(?:Over|Under)full \\[hv]box|"
    r"^(?:LaTeX|Package \S+|Class \S+) Warning:"
)


def build(source, engine, root):
    work = root / source.stem
    work.mkdir()
    shutil.copyfile(source, work / source.name)
    command = [
        engine, "-no-shell-escape", "-interaction=nonstopmode",
        "-file-line-error", "-halt-on-error", source.name,
    ]
    for _ in range(3):
        run = subprocess.run(command, cwd=work, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True, errors="replace")
        if run.returncode:
            raise SystemExit("\n".join(run.stdout.splitlines()[-50:]))
    log = (work / source.with_suffix(".log").name).read_text(errors="replace")
    issues = [line for line in log.splitlines() if ISSUE.search(line)]
    if issues:
        raise SystemExit("\n".join(issues))
    return work / source.with_suffix(".pdf").name


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--japanese", action="store_true",
                        help="also build main-ja.pdf with LuaLaTeX")
    args = parser.parse_args()
    papers = [(PAPER / "main.tex", "pdflatex")]
    if args.japanese:
        papers.append((PAPER / "main-ja.tex", "lualatex"))
    for _, engine in papers:
        if not shutil.which(engine):
            raise SystemExit("Missing TeX engine: " + engine)
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        outputs = [build(source, engine, root) for source, engine in papers]
        # Archive exactly the English source compiled above. Do not glob paper/.
        source = outputs[0].with_suffix(".tex")
        archive = root / "hexagon.zip"
        info = zipfile.ZipInfo("main.tex", (1980, 1, 2, 0, 0, 0))
        info.create_system = 3
        info.external_attr = 0o100644 << 16
        with zipfile.ZipFile(archive, "w") as z:
            z.writestr(info, source.read_bytes(), compress_type=zipfile.ZIP_DEFLATED)
        with zipfile.ZipFile(archive) as z:
            if z.namelist() != ["main.tex"] or z.read("main.tex") != papers[0][0].read_bytes():
                raise SystemExit("Source archive validation failed")
        OUT.mkdir(parents=True, exist_ok=True)
        for file in outputs + [archive]:
            dest = OUT / file.name
            shutil.copyfile(file, dest)
            print(dest.relative_to(PROJECT))


if __name__ == "__main__":
    main()
