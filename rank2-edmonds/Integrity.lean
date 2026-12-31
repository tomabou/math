import Rank2
import Lean.Util.CollectAxioms

/-!
Check all constants, including private declarations and generated
auxiliaries, in the imported project and in the bundled matrix
multiplication library. The ordinary kernel replay is a separate check.
-/

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  unless env.contains `Rank2.compiled do
    throwError "Missing main theorem"
  let mut own : Nat := 0
  let mut lib : Nat := 0
  let mut checked : Nat := 0
  let mut helpers : Nat := 0
  let mut axioms : NameSet := {}
  for mod in env.header.modules, data in env.header.moduleData do
    if (`Rank2).isPrefixOf mod.module then
      own := own + 1
    else if (`OAI).isPrefixOf mod.module then
      lib := lib + 1
    else
      continue
    for c in data.constants do
      checked := checked + 1
      if c.isUnsafe then
        throwError "Unexpected unsafe declaration {c.name}"
      -- Lean generates partial implementation helpers for total
      -- recursive definitions. Also check their axiom dependencies.
      if c.isPartial then
        unless c.name.toString.endsWith "._unsafe_rec" do
          throwError "Unexpected partial declaration {c.name}"
        helpers := helpers + 1
      for ax in ← collectAxioms c.name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{mod.module} declaration {c.name} depends on {ax}"
        axioms := axioms.insert ax
  unless own > 0 && lib > 0 && checked > 0 do
    throwError "Missing project or vendor declarations"
  logInfo m!"Rank2 modules {own}, OAI modules {lib}"
  logInfo m!"Checked {checked} declarations, including {helpers} generated recursion helpers"
  logInfo m!"Axioms {axioms.toArray}"

