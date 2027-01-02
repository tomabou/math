import Elementary15
import Lean.Util.CollectAxioms
import Lean.Util.Sorry

/-! Check every bundled declaration in the transitive import closure of the
public result. The module of origin also identifies private declarations
and results added in a namespace owned by another library. -/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  -- If available, compare the compiled import graph with the source list.
  -- The other libraries include further sources for backwards compatibility.
  let manifest : System.FilePath := "checks15/proof-inputs.sha256"
  let check ← manifest.pathExists
  let mut listed : Std.HashSet String := {}
  let mut listed15 : Nat := 0
  if check then
    for row in (← IO.FS.readFile manifest).splitOn "\n" do
      if row.isEmpty then continue
      let [_, path] := row.splitOn "  " | throwError "invalid record in {manifest}"
      if listed.contains path then throwError "duplicate path {path} in {manifest}"
      listed := listed.insert path
      if path == "NR15.lean" || (path.startsWith "NR15/" && path.endsWith ".lean") then
        listed15 := listed15 + 1
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for lib in #[`NR15, `NR53, `UMP, `OAI, `Elementary15, `Scope15, `NaturalLog15, `Independence15] do
    let mut modCount : Nat := 0
    let mut declCount : Nat := 0
    let mut proofCount : Nat := 0
    let mut used : NameSet := {}
    for m in env.header.moduleNames, md in env.header.moduleData do
      unless lib.isPrefixOf m do continue
      if check then
        let path := m.toString.replace "." "/" ++ ".lean"
        unless listed.contains path do throwError "missing source path {path} in {manifest}"
      modCount := modCount + 1
      for c in md.constants do
        declCount := declCount + 1
        if c.isTheorem then proofCount := proofCount + 1
        if let .axiomInfo _ := c then
          throwError "axiom {c.name} declared in {m}"
        if c.type.hasSorry || (c.value? true).any (·.hasSorry) then
          throwError "sorry in {c.name} from {m}"
        for ax in ← collectAxioms c.name do
          unless allowed.contains ax do
            throwError "unexpected axiom {ax} in {c.name} from {m}"
          used := used.insert ax
    if check && lib == `NR15 && modCount != listed15 then
      throwError "imported {modCount} NR15 modules but {manifest} lists {listed15}"
    if modCount == 0 || proofCount == 0 then
      throwError "empty library {lib}"
    logInfo m!"{lib} | {modCount} modules | {declCount} declarations | {proofCount} theorems | {used.toArray.qsort Name.lt}"
  if check then
    logInfo m!"Verified source paths against {manifest}, including all {listed15} NR15 modules"
