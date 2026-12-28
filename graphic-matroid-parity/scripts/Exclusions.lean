import Lean

/-!
# Check the exclusion boundary of kernel replay

    lake env lean -DwarningAsError=true --run scripts/Exclusions.lean
    lake env lean -DwarningAsError=true --run scripts/Exclusions.lean --list

Walk types, stored values (including proofs), mutual blocks and inductive
metadata. Follow the imported binding and every local body for a repeated
name. The search crosses module boundaries, including external libraries.
This is a dependency diagnostic on build products. It does not run a kernel
replay or inspect native executable code.
-/

open Lean

private def roots : Array Name := #[
  `GMP.main, `GMP.MainStatement, `GMP.GraphicCode, `GMP.Execution.Code,
  `GMP.Execution.Code.eval, `GMP.Execution.Code.Executes, `GMP.Execution.Code.realize,
  `GMP.uniform_solver, `GMP.simplified, `GMP.safe_access, `GMP.adaptive,
  `GMP.sensitive, `GMP.safeguarded]

private def refs (ci : ConstantInfo) : NameSet := Id.run do
  let mut s := ci.getUsedConstantsAsSet
  for n in ci.all do s := s.insert n
  match ci with
  | .ctorInfo v => s := s.insert v.induct
  | .recInfo v =>
    for rule in v.rules do
      s := (s.insert rule.ctor) ++ rule.rhs.getUsedConstantsAsSet
  | _ => pure ()
  return s

private def excluded (ci : ConstantInfo) : Bool := ci.isUnsafe || ci.isPartial

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--list"] do
    throw <| IO.userError "Usage: Exclusions.lean [--list]"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `GMP}] {}
  let h := env.header
  unless h.moduleNames.size == h.moduleData.size do
    throw <| IO.userError "incomplete imported module table"
  let mut versions : Std.HashMap Name (Array ConstantInfo) := {}
  let mut skipped : NameSet := {}
  let mut unsafeCount := 0
  let mut partialCount := 0
  let mut entries := 0
  let mut modules := 0
  for i in [:h.moduleNames.size] do
    let mod := h.moduleNames[i]!
    unless (`GMP).isPrefixOf mod do continue
    modules := modules + 1
    for ci in h.moduleData[i]!.constants do
      entries := entries + 1
      versions := versions.insert ci.name ((versions.getD ci.name #[]).push ci)
      if excluded ci then
        if skipped.contains ci.name then
          throw <| IO.userError s!"repeated excluded name {ci.name}"
        skipped := skipped.insert ci.name
        if ci.isUnsafe then unsafeCount := unsafeCount + 1 else partialCount := partialCount + 1
        if args == ["--list"] then
          let kind := if ci.isUnsafe then "unsafe" else "partial"
          IO.println s!"{kind}\t{mod}\t{ci.name}"
  IO.println s!"Local modules {modules}, entries {entries}, names {versions.size}."
  IO.println s!"Excluded local names: {unsafeCount} unsafe and {partialCount} partial."
  for n in skipped do
    unless (versions.getD n #[]).size == 1 do
      throw <| IO.userError s!"mixed local safety flags for {n}"
  let mut seen : Std.HashSet Name := {}
  let mut localCount := 0
  for root in roots do
    unless versions.contains root do throw <| IO.userError s!"unknown local root {root}"
    if seen.contains root then continue
    let mut todo := #[root]
    seen := seen.insert root
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      let some ci := env.constants.find? n | throw <| IO.userError s!"missing {n}"
      if versions.contains n then localCount := localCount + 1
      for decl in (versions.getD n #[]).push ci do
        if skipped.contains n || excluded decl then
          throw <| IO.userError s!"{root} reaches excluded {n}"
        for ref in refs decl do
          unless seen.contains ref do
            seen := seen.insert ref
            todo := todo.push ref
    IO.println s!"Through {root}: {seen.size} names, including {localCount} local."
  IO.println s!"No excluded name reachable from the {roots.size} roots."
