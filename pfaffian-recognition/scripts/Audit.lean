import PfaffianRecognition
import Lean.Util.CollectAxioms

/-!
Inspect every declaration of every local proof module. Ensure that the
entry point imports the full project and that compiler-generated unsafe
recursion helpers are outside the dependency closure of the main proof.
-/

open Lean

#check Pfaffian.pfaffian_recognition_in_p
#print axioms Pfaffian.pfaffian_recognition_in_p

run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let (_, used) := ((CollectAxioms.collect ``Pfaffian.pfaffian_recognition_in_p).run env).run {}
  let mut roots := #[`PfaffianRecognition]
  for file in ← System.FilePath.readDir "PfaffianRecognition" do
    if file.path.extension == some "lean" then
      roots := roots.push (.str `PfaffianRecognition file.path.fileStem.get!)
  let mut entries := 0
  let mut helpers := 0
  let mut state : CollectAxioms.State := {}
  for name in roots do
    let some i := modules.idxOf? name
      | throwError "The audit entry point omits {name}"
    let data := env.header.moduleData[i]!
    for decl in data.constNames do
      let some ci := env.checked.get.find? decl
        | throwError "Missing kernel entry for {decl}"
      if ci.isUnsafe || ci.isPartial then
        unless decl.toString.endsWith "._unsafe_rec" && !used.visited.contains decl do
          throwError "Unexpected nonlogical entry {decl}"
        helpers := helpers + 1
    let (_, result) := ((data.constNames.forM CollectAxioms.collect).run env).run state
    state := result
    entries := entries + data.constNames.size
  unless roots.size > 1 do throwError "Missing proof directory"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do
      throwError "Unexpected axiom {name}"
  logInfo m!"Checked {entries} declarations in {roots.size} modules"
  logInfo m!"Compiler recursion helpers unused by the main proof: {helpers}"
  logInfo m!"Axioms of all project declarations: {state.axioms}"
