import GMP
import Lean

/-!
# Inspect declarations in every imported project module

The driver compares these module names with the source tree. The audit
uses Lean's dependency data on the imported declarations, including
private and generated declarations. No particular theorem name is
needed for the coverage check.
-/

open Lean

namespace ProjectReview

private def trusted (name : Name) : Bool :=
  name == `propext || name == `Classical.choice || name == `Quot.sound

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let h := env.header
  unless h.moduleNames.size == h.moduleData.size do
    throwError "incomplete imported module table"
  let mut first : Std.HashMap Name Expr := {}
  let mut repeats := 0
  let mut different := 0
  let mut inequivalent := 0
  for idx in [:h.moduleNames.size] do
    let mod := h.moduleNames[idx]!
    unless (Name.mkSimple "GMP").isPrefixOf mod do continue
    let all := h.moduleData[idx]!.constants
    let mut proofs := 0
    for entry in all do
      match entry with
      | .axiomInfo info => throwError "local axiom in module {mod} at {info.name}"
      | .thmInfo info =>
        proofs := proofs + 1
        if let some ref := first[info.name]? then
          repeats := repeats + 1
          unless Expr.equal info.value ref do different := different + 1
          unless Expr.eqv info.value ref do inequivalent := inequivalent + 1
        else
          first := first.insert info.name info.value
      | _ => pure ()
      let deps ← collectAxioms entry.name
      for ax in deps do
        unless trusted ax do
          throwError "forbidden dependency {ax} in module {mod} at {entry.name}"
      -- Lean may merge proofs of the same theorem from different modules.
      -- The axiom index keeps the first module for a given name. Inspect
      -- direct references in every additional body as well.
      if (env.getModuleIdxFor? entry.name).map (·.toNat) != some idx then
        for ref in entry.getUsedConstantsAsSet do
          for ax in (← collectAxioms ref) do
            unless trusted ax do
              throwError "forbidden dependency {ax} in module {mod} at {entry.name} via {ref}"
    IO.println s!"GMP-AUDIT {mod} {all.size} {proofs}"

  IO.println s!"Repeated local theorems: {repeats}. Compared with the first local body, {different} differ structurally and {inequivalent} differ up to alpha equivalence."

end ProjectReview
