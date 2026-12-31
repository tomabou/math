import Rank2.Compiled
import Lean.Util.FoldConsts
import Lean.DeclarationRange

/-!
Optional reading aid. This file is not imported by any proof.
Follow the references in the kernel declarations, restricted to
the two libraries in this archive. The parent column records one
shortest route from the main theorem, not the full set of edges.
-/
open Lean in
set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let db := env.checked.get
  let localModule := fun (n : Name) => do
    let idx ← env.getModuleIdxFor? n
    let entry ← env.header.modules[idx.toNat]?
    let m := entry.module
    if (`Rank2).isPrefixOf m || (`OAI).isPrefixOf m then some m else none
  let root := `Rank2.compiled
  let mut layer : List (Name × Name) := [(root, .anonymous)]
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut depth := 0
  let mut rows : Array String := #["depth\tdeclaration\tfile\tline\tparent"]
  while !layer.isEmpty do
    let mut next : List (Name × Name) := []
    for (n, p) in layer do
      let some m := localModule n | throwError "Missing module for {n}"
      let some d := db.find? n | throwError "Missing declaration {n}"
      let line := match ← findDeclarationRanges? n with
        | some r => toString r.selectionRange.pos.line
        | none => ""
      let file := (if (`OAI).isPrefixOf m then "vendor/" else "") ++
        (m.toString.replace "." "/") ++ ".lean"
      let parent := if p.isAnonymous then "" else p.toString
      rows := rows.push (String.intercalate "\t" [toString depth, n.toString, file, line, parent])
      for a in d.getUsedConstantsAsSet.toArray.qsort Name.lt do
        if !seen.contains a && (localModule a).isSome then
          next := (a, n) :: next
          seen := seen.insert a
    depth := depth+1
    layer := next.reverse
  IO.println (String.intercalate "\n" rows.toList)
