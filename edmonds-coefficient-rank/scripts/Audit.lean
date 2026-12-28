import Examples
import ReadingExamples
import Lean.Util.CollectAxioms

/-!
Run at the Lean project root after the build. The same traversal as
`#print axioms` is shared across all declarations in the project.
The separate check of the entry point prints its own dependencies.
-/

open Lean

#check BoundedRank.fixed_coefficient_rank
#print axioms BoundedRank.fixed_coefficient_rank

run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let (_, mainOnly) := ((CollectAxioms.collect ``BoundedRank.fixed_coefficient_rank).run env).run {}
  let mut generated := 0
  let mut roots := 0
  let mut decls := 0
  let mut state : CollectAxioms.State := {}
  for file in ← System.FilePath.readDir "." do
    if file.path.extension == some "lean" then
      let name := file.path.fileStem.get!.toName
      let some i := modules.idxOf? name
        | throwError "The audit entry point omits {name}"
      let data := env.header.moduleData[i]!
      for decl in data.constNames do
        let some ci := env.checked.get.find? decl
          | throwError "No kernel entry for {decl}"
        if ci.isUnsafe || ci.isPartial then
          unless decl.toString.endsWith "._unsafe_rec" && !mainOnly.visited.contains decl do
            throwError "Unexpected nonlogical entry {decl}"
          generated := generated + 1
      let (_, result) := ((data.constNames.forM CollectAxioms.collect).run env).run state
      state := result
      roots := roots + 1
      decls := decls + data.constNames.size
  unless roots > 0 do throwError "No project modules found"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do
      throwError "Unexpected axiom {name}"
  logInfo m!"Excluded by leanchecker, compiler recursion helpers unused by the main proof: {generated}"
  logInfo m!"Checked {decls} declarations in {roots} modules. Axioms {state.axioms}"
