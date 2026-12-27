import WLMI

/-!
# Check the links from the manuscript to compiled Lean declarations

This optional editorial check verifies the source file and line reported by
Lean, then finds the cited name or its abbreviation on the linked TeX line.
It does not check the mathematics of the surrounding paragraph.
-/
open Lean

private def citationAt (line full : String) : Bool :=
  ((line.splitOn "\\code{").drop 1).any fun rest =>
    let key := (rest.splitOn "}").headD ""
    key == full || full.endsWith ("." ++ key)

set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut files : Std.HashMap String (Array String) := {}
  for row in (← IO.FS.lines "docs/paper-map.md") do
    unless row.startsWith "| [§" do continue
    let [_, left, right] := row.splitOn "](../" | throwError "Bad links in {row}"
    let [_, label, _, source, _] := row.splitOn "`" | throwError "Bad entry in {row}"
    let full := if label.startsWith "WLMI." || label.startsWith "OAI." then label
      else "WLMI." ++ label
    let id := full.toName
    let some idx := env.getModuleIdxFor? id | throwError "Unknown declaration {full}"
    let some pos ← findDeclarationRanges? id | throwError "No source location for {full}"
    let file := (env.header.modules[idx.toNat]!.module.toString.replace "." "/") ++ ".lean"
    let n := pos.selectionRange.pos.line
    unless right.startsWith s!"{file}#L{n})" && source == s!"{file}:{n}" do
      throwError "Expected {file}:{n} for {full}"
    let [path, number] := ((left.splitOn ")").headD "").splitOn "#L"
      | throwError "Bad TeX link for {full}"
    unless path.startsWith "paper/" && path.endsWith ".tex" && !(path.contains "..") do
      throwError "Unexpected TeX path {path}"
    let some i := number.toNat? | throwError "Bad TeX line for {full}"
    if !files.contains path then files := files.insert path (← IO.FS.lines path)
    let some line := (files.getD path #[])[i-1]? | throwError "No line {i} in {path}"
    unless i > 0 && citationAt line full do
      throwError "Missing citation for {full} at {path}:{i}"
    checked := checked + 1
  if checked == 0 then throwError "The paper index is empty"
  logInfo m!"Checked {checked} links from the TeX sources to Lean declarations."
