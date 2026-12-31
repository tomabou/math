import NR53
import Lean.Util.CollectAxioms

/-!
Audit the declarations by the module they were compiled in, including private
names. Lean computes the transitive axiom set, including dependencies outside
the three packages. This check is a consumer of the library.
-/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for lib in #[`NR53, `UMP, `OAI] do
    let mut decls : Nat := 0
    let mut proofs : Nat := 0
    let mut mods : Nat := 0
    let mut matched : Nat := 0
    let mut used := ({} : NameSet)
    for m in env.header.moduleNames, md in env.header.moduleData do
      unless lib.isPrefixOf m do continue
      mods := mods + 1
      if lib == `NR53 then
        let path := m.toString.replace "." "/" ++ ".lean"
        let src ← IO.FS.readFile path
        let mut doc := false
        for s in src.splitOn "\n" do
          let t := s.trimAscii.toString
          if doc || t.startsWith "/-" then
            doc := !(t.contains "-/")
            continue
          let line := (((t.replace "@[simp] " "").replace
            "@[elab_as_elim] " "").replace "private theorem " "theorem ")
          unless line.startsWith "theorem " || line.startsWith "lemma " do continue
          let head := ((line.splitOn " ")[1]?).getD ""
          let stem := (((head.replace "«" "").replace "»" "").replace ":" "")
          let found := md.constants.any fun c => c.isTheorem &&
            (((c.name.toString.replace "«" "").replace "»" "").endsWith ("." ++ stem))
          if found then
            matched := matched + 1
          else
            logError m!"missing theorem {stem} from {m}"
      for c in md.constants do
        decls := decls + 1
        if c.isTheorem then proofs := proofs + 1
        for ax in ← collectAxioms c.name do
          unless allowed.contains ax do
            throwError "unexpected axiom {ax} in {c.name} from {m}"
          used := used.insert ax
    if mods == 0 || decls == 0 || proofs == 0 then
      throwError "empty library {lib}"
    if lib == `NR53 then logInfo m!"NR53 source theorems matched {matched}"
    logInfo m!"{lib} | {mods} modules | {decls} declarations | {proofs} theorems | axioms {used.toArray.qsort Name.lt}"
