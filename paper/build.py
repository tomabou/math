"""Build the paper in isolation and optionally package its pdfLaTeX sources."""

import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


HERE = Path(__file__).resolve().parent
INPUT = re.compile(r"^\\input\{([A-Za-z0-9-]+)\}[ \t]*$", re.M)


def sources():
    """This paper uses direct inputs, inline references and a TikZ figure."""
    main = HERE / "main.tex"
    names = INPUT.findall(main.read_text(encoding="utf-8"))
    if not names or len(names) != len(set(names)):
        raise SystemExit("Check the section inputs in main.tex.")
    return [main] + [HERE / (name + ".tex") for name in names]


def standalone(files):
    parts = {f.stem: f.read_text(encoding="utf-8").rstrip("\n") for f in files}
    def include(match):
        name = match[1]
        return f"% Begin {name}.tex\n{parts[name]}\n% End {name}.tex"
    return INPUT.sub(include, parts["main"]) + "\n"


def compile_tex(work):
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
                ("undefined references", "multiply defined", "Rerun to get",
                 "Overfull", "LaTeX Warning:", "duplicate ignored"))]
    if warnings:
        raise SystemExit("\n".join(warnings))
    return work / "main.pdf"


def build():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zip", metavar="FILE", type=Path,
                        help="write a flat source ZIP to a new file")
    parser.add_argument("--single", metavar="FILE", type=Path,
                        help="build and write a self-contained TeX file")
    args = parser.parse_args()
    for dest, suffix in ((args.zip, ".zip"), (args.single, ".tex")):
        if dest and (dest.exists() or dest.suffix.lower() != suffix):
            parser.error(f"Choose a new filename ending in {suffix}")
    files = sources()
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        for src in files:
            shutil.copyfile(src, work / src.name)
        pdf = compile_tex(work)
        if args.single:
            flat = work / "single"
            flat.mkdir()
            (flat / "main.tex").write_text(standalone(files), encoding="utf-8")
            single_pdf = compile_tex(flat)
            if shutil.which("pdftotext"):
                def extract(path):
                    return subprocess.check_output(["pdftotext", "-layout", str(path), "-"])
                if extract(pdf) != extract(single_pdf):
                    raise SystemExit("The two PDF text layouts differ.")
                print("The two PDF text layouts match.")
            with args.single.open("xb") as out:
                out.write((flat / "main.tex").read_bytes())
            print("Wrote", args.single)
        shutil.copyfile(pdf, HERE / "main.pdf")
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
