import Lean

/-!
# Following a declaration from the main theorem

After building GMP, run for example

    lake env lean --run scripts/Explore.lean GMP.Capped.price_bound GMP.Batch.maximum

The search follows references in the types and bodies of local declarations,
including private and generated names. It stops at external modules.
This is a navigation aid. Kernel replay and the axiom audit are separate.
-/

open Lean

namespace Explore

abbrev Index := Std.HashMap Name (Name × ConstantInfo)
abbrev Parents := Std.HashMap Name Name

def index : IO Index := do
  let mut todo := #[Name.mkSimple "GMP"]
  let mut seen : NameSet := {}
  let mut items : Index := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let (data, _) ← readModuleData (← findOLean name)
    if data.isModule then throw <| IO.userError s!"Unexpected split module {name}"
    for dep in data.imports do
      if (Name.mkSimple "GMP").isPrefixOf dep.module then
        todo := todo.push dep.module
    for ci in data.constants do
      items := items.insert ci.name (name,ci)
  IO.println s!"Read {seen.size} modules with {items.size} distinct local declaration names."
  return items

def search (table : Index) (start : Name) : IO Parents := do
  let mut queue := #[start]
  let mut parents : Parents := {}
  parents := parents.insert start start
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    let some (_,ci) := table[n]? | throw <| IO.userError s!"Missing local declaration {n}"
    for dep in ci.getUsedConstantsAsSet do
      if table.contains dep && !parents.contains dep then
        parents := parents.insert dep n
        queue := queue.push dep
  IO.println s!"Reached {parents.size} local declarations from {start}, including the root."
  return parents

def report (table : Index) (parents : Parents) (start target : Name) : IO Unit := do
  IO.println ""
  unless table.contains target do
    throw <| IO.userError s!"Unknown local name {target}. Supply a fully qualified name."
  unless parents.contains target do
    IO.println s!"No local dependency path from {start} to {target}."
    return
  let mut atName := target
  let mut path := [target]
  while atName != start do
    let some fromName := parents[atName]? | throw <| IO.userError "Missing predecessor."
    atName := fromName
    path := atName :: path
  for n in path do
    let some (m,_) := table[n]? | throw <| IO.userError s!"Missing source for {n}"
    let file := m.toString.replace "." "/"
    IO.println s!"{n}    {file}.lean"

end Explore

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := if args.isEmpty then
      ["GMP.Instance.forest_iff_no_cycle", "GMP.Execution.Code.scalar_spec",
       "GMP.Execution.Code.executes_iff", "GMP.Cost.Sparse.representable",
       "GMP.Execution.Table.writeCells_realizes", "GMP.Screen.guarantee", "GMP.Screen.front_spec",
       "GMP.Search.U1.correct", "GMP.Capped.price_bound", "GMP.Batch.maximum"]
    else args
  let start := Name.str (Name.mkSimple "GMP") "main"
  let table ← Explore.index
  let parents ← Explore.search table start
  for name in names do
    Explore.report table parents start name.toName
