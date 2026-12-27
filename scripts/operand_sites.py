"""Index direct references in the dependencies of Setup.prepared_sourced."""

import argparse
from collections import defaultdict
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "docs" / "operand-sites.md"
SECTIONS = {
    "Setup and translation": (
        "weightbits",
        "The compiler has a uniform bound for its literals and multiplication operands. "
        "The translation of time limits uses the short pace factor.",
    ),
    "Auxiliary field and sampling": (
        "rational",
        "Subset sums use the input denominator. Each power takes one further copy "
        "of a fixed base. The companion matrix and unit columns have bounded coefficients.",
    ),
    "Chart selection, lifting and checks": (
        "heights",
        "Each change starts with a retained chart and the trial's letters. "
        "The small inverse, the mixed panel and the support checks are local computations. "
        "After a failed guard the saved chart is still available.",
    ),
    "Elimination, pivots and delayed representations": (
        "pivotbits",
        "Use replacement minors for a pivot reciprocal, the original residual "
        "history for a quadrant, and affine updates for buffered corrections. "
        "Masked queries use bounded coefficients and partial dot products.",
    ),
    "Deterministic solver and dimension reductions": (
        "pivotbits",
        "Use the original augmented table for both deterministic dictionaries, "
        "the residual history for masks, and the kernel of a raw prefix for tall inputs.",
    ),
    "Weights and auxiliary real computations": (
        "weightbits",
        "The real factors come from powers of two, integral ranks, digit prices, "
        "the forest width and its rate. The radius uses counted denominators. "
        "A lift multiplies a correction by a rank or by a scale.",
    ),
    "Coefficient construction and validation": (
        "weightbits",
        "Bound every slot assignment, including rejected candidates. Interpolation multiplies by node differences "
        "or their reciprocals. A tensor word uses fresh factors and a coloring test uses "
        "one miss probability per factor. The validator uses sums of products.",
    ),
    "Product application": (
        "pivotbits",
        "Use the coefficient pool for each linear stage and the two encoded "
        "inputs for the bilinear stage. An exact completed product can be "
        "bounded directly from its mathematical inputs.",
    ),
    "Indices and layout": (
        "weightbits",
        "Address computations use dimension bounds, fixed bases, counters "
        "and loop positions. The untruncated product is bounded before taking a cap.",
    ),
    "Instruction definitions and proofs about instructions": (
        "audit",
        "These include generic constructors, interpreters, recursors and proofs "
        "of equivalence. Their presence in a dependency list does not identify "
        "an extra step of the run.",
    ),
}


def section(module, name, refs):
    family = module.split(".")[0]
    if family == "ColorHeight" and (name.startswith("WLMI.Design.") or name == "WLMI.ColorHeight.missExpr"):
        return 6
    if name == "WLMI.NumberHeight.Basis.update":
        return 6
    if family in ("ColorHeight", "BodyHeight", "NumberHeight", "ThreadBits") or module == "SetupHeight.ThreadMachine":
        return 9
    if family in ("Generator", "WeightBits"):
        return 0
    if family in ("Language", "Uniformity") or module in (
        "Extension.ThreadPair", "Extension.ThreadTime", "Circuits.Slots"
    ):
        return 9
    if family == "Extension":
        return 1
    if family in ("Circuits", "Tensors"):
        return 6
    if family == "Products":
        return 7 if "WLMI.Model.Build.kmul" in refs else 8
    if family in ("Fallback", "Reduction") and "WLMI.Model.Atom.nmul" not in refs:
        return 4
    if "WLMI.Model.Atom.nmul" in refs:
        return 8
    if "WLMI.Model.Build.rt" in refs or "WLMI.Model.Build.rd" in refs:
        return 5
    if module == "Algebra.Padding":
        return 7
    if family in ("Pairs", "Recursion", "Height") or module == "Algebra.WoodCode":
        return 2
    if family in ("Algebra", "Delay", "Arrays", "Blocking"):
        return 3
    raise ValueError(f"Review {name} in {module} before assigning a section")


def render(report):
    groups = defaultdict(lambda: defaultdict(list))
    seen = total = located = 0
    for line in report.splitlines():
        if line.startswith("Scanned "):
            seen = int(line.split()[1])
        if not line.startswith("SITE WLMI."):
            continue
        module, pos, name, labels = line.removeprefix("SITE WLMI.").split("|")
        total += 1
        if pos == "0":
            continue
        located += 1
        which = section(module, name, labels.split(","))
        path = "WLMI/" + module.replace(".", "/") + ".lean"
        if not 1 <= int(pos) <= len((ROOT / path).read_text(encoding="utf-8").splitlines()):
            raise ValueError(f"Outdated declaration range for {name}")
        label = name.removeprefix("WLMI.")
        groups[which][module].append(
            (int(pos), f"[`{label}`](../{path}#L{pos})")
        )
    if not (seen and total and len(groups) == len(SECTIONS)):
        raise ValueError("Incomplete declaration index")
    result = [
        "# Products and inversions in the compiler's dependencies", "",
        "[Verification scope](../paper/audit.tex) · [Paper to Lean](paper-map.md) · "
        "[Trace bound](../WLMI/History/Polynomial.lean)", "",
        "This is a source index for reviewing Section 11. The [Lean query]"
        "(../scripts/OperandSites.lean) starts at "
        "[`Setup.prepared_sourced`](../WLMI/ThreadBits/PreparedSource.lean) and traverses "
        "the local WLMI constants in types and bodies. It looks for direct references "
        "to the five nonlinear instructions, the setup multiplication and the listed "
        "builders, including those inside the coefficient language.", "",
        f"The query visited {seen:,} declarations. Of the {total} matches, {located} "
        "have source positions and appear below. The other matches, including generated "
        "proofs and auxiliary functions, are visible in the raw report.", "",
        "The groups give the relevant mathematical arguments. The dependency query "
        "also counts references in types and proofs. It cannot determine which branch "
        "runs or supply the operand invariant for a particular loop iteration. "
        "[Section 12](../paper/audit.tex) explains how the proof bounds the operands "
        "of the executed instructions on every tape.", "",
        "Run the following from the project root after building WLMI.", "",
        "```sh", "lake env lean scripts/OperandSites.lean",
        "python3 scripts/operand_sites.py --check", "```", "",
    ]
    for i, (title, (paper, text)) in enumerate(SECTIONS.items()):
        result.extend([
            "## " + title, "", text + f" [Paper](../paper/{paper}.tex)", "",
            "| Module | Direct references |", "|---|---|",
        ])
        for module, items in sorted(groups[i].items()):
            refs = ", ".join(link for _, link in sorted(items))
            result.append(f"| `{module}` | {refs} |")
        result.append("")
    return "\n".join(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the saved index")
    args = parser.parse_args()
    proc = subprocess.run(
        ["lake", "env", "lean", "scripts/OperandSites.lean"], cwd=ROOT,
        capture_output=True, encoding="utf-8",
    )
    if proc.returncode or re.search(r"(warning|error):", proc.stdout + proc.stderr):
        raise SystemExit(proc.stdout + proc.stderr)
    page = render(proc.stdout)
    if args.check:
        if page != OUTPUT.read_text(encoding="utf-8"):
            raise SystemExit("Operand index changed. Review the references before rebuilding it.")
        print("Operand index matches the Lean declaration query.")
    else:
        OUTPUT.write_text(page, encoding="utf-8")
        print(f"Wrote {OUTPUT}")


if __name__ == "__main__":
    main()
