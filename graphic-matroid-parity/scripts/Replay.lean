import Lean.Replay

/-!
# Kernel replay of the local import closure

Invoke this as a separate process with `lake env lean --run scripts/Replay.lean`.
Read the local object files directly. Collect only the external imports in
the starting environment. Replay the local declarations in one kernel rather
than repeatedly loading mathlib and UMP for each project module.

This lightweight replay uses the same Lean kernel as `leanchecker`. A full
replay including external imports uses `lake env leanchecker --fresh GMP`.
Neither tool is an independent kernel implementation.
-/

open Lean

private def isLocal (n : Name) : Bool := (Name.mkSimple "GMP").isPrefixOf n

/-- Lean's replay map keeps one declaration per name. Check each displaced
proof too, with its original type and proof term. Each trial uses the
same checked environment and discards the resulting extension. -/
private def replayExtra (env : Kernel.Environment) (extra : Array ConstantInfo) : IO Unit := do
  let fresh := `_GMPReplayCandidate
  if (env.find? fresh).isSome then
    throw <| IO.userError s!"scratch name already used: {fresh}"
  let mut different := 0
  for ci in extra do
    let .thmInfo t := ci | throw <| IO.userError s!"repeated non-theorem {ci.name}"
    let some (.thmInfo u) := env.find? t.name |
      throw <| IO.userError s!"missing theorem for {t.name}"
    unless t.type == u.type && t.levelParams == u.levelParams &&
        t.all == [t.name] && u.all == t.all do
      throw <| IO.userError s!"incompatible repeated theorem {t.name}"
    if ci.getUsedConstantsAsSet.contains t.name then
      throw <| IO.userError s!"self-reference in repeated theorem {t.name}"
    if !t.value.equal u.value then different := different + 1
    let trial := Declaration.thmDecl { t with name := fresh, all := [fresh] }
    match env.addDeclCore 0 0 trial (cancelTk? := none) with
    | .ok _ => pure ()
    | .error ex =>
      let msg ← ex.toMessageData {} |>.toString
      throw <| IO.userError s!"while replaying another proof of {t.name}:\n{msg}"
  IO.println s!"Rechecked {extra.size} further proofs."
  IO.println s!"Bodies differing syntactically from the retained proof: {different}."

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut todo := #[Name.mkSimple "GMP"]
  let mut seen : NameSet := {}
  let mut deps : Array Import := #[]
  let mut localCount := 0
  let mut entries : Std.HashMap Name ConstantInfo := {}
  let mut extra : Array ConstantInfo := #[]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    unless isLocal name do
      deps := deps.push { module := name }
      continue
    localCount := localCount + 1
    let path ← findOLean name
    let (data, _) ← readModuleData path
    if data.isModule then
      throw <| IO.userError s!"split module {name}, use leanchecker --fresh GMP"
    for dependency in data.imports do
      todo := todo.push dependency.module
    for ci in data.constants do
      if let some old := entries[ci.name]? then
        extra := extra.push old
      entries := entries.insert ci.name ci
  let base ← importModules deps {} (trustLevel := 0)
  if base.header.moduleNames.any isLocal then
    throw <| IO.userError "a local declaration could have entered the external base"
  let duplicates := extra.size
  let mut skipped := 0
  for (key, ci) in entries do
    if ci.isUnsafe || ci.isPartial then
      skipped := skipped + 1
    else if (base.toKernelEnv.find? key).isSome then
      -- Lean.Replay also skips matching theorems from the imported base.
      extra := extra.push ci
  IO.println s!"Local closure: {localCount} modules, {entries.size} named declarations"
  IO.println s!"Duplicates: {duplicates}. Unsafe or partial, excluded by Lean.Replay: {skipped}."
  IO.println s!"Local names also in the external base: {extra.size - duplicates}."
  IO.println s!"Starting kernel replay over {base.header.moduleNames.size} external modules."
  let checked ← base.toKernelEnv.replay entries
  for (key, ci) in entries do
    unless ci.isUnsafe || ci.isPartial do
      unless (checked.find? key).isSome do
        throw <| IO.userError s!"missing declaration after replay: {key}"
  replayExtra checked extra
  IO.println "Kernel replay completed."
