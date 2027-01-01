import FastLDMI.Gate.Route.Activities
import FastLDMI.Audit.CallTree.Recursive

/-! # Projection of command arguments, replies and charges inside a recursive log -/

namespace FastLDMI.Gate.Recursive
open Numeric Numeric.Entry Global CallTree
open CallTree.Recursive (Trace Tape Event steps walk Datum block spine body frames
  chainLog chain_time solve_iff body_time wrap)
noncomputable section
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3800
set_option maxHeartbeats 270000
set_option linter.unusedSectionVars false


variable {K : Type} [Field K] [DecidableEq K] {i : ℕ}
  {p q : Bank (rows i) i K} {j : Datum i K}
  {s : Raw.Bundle i K} {y : TS2.Recursive.Log i K} {t : ℕ}

abbrev Atom (p : Bank (rows i) i K) := Leaf (Raw.storage (Logger.room i) p) (Raw.machine p)

/-- These are exactly the leaves that can issue commands, in order.
The gauge and the digit driver themselves issue no such commands. -/
def inputs : Event p → List (Atom p)
  | .unit _ => []
  | .first _ c => c.log
  | .next _ c => c.log

def record (a : Atom p) :=
  (Console.interface (p:=p) (h:=Logger.room i) a, a.ticks)

def billed (l : Tape p) := (l.flatMap inputs).map (record (p:=p))

def route (f : Trace p) := (billed f.tape).map Prod.fst

theorem charged (l : Tape p) :
    ∀ B r a w k, (Console.Activity.command B r a w,k) ∈ billed l →
      Global.execute p B r a w k := by
  intro B r a w k e
  obtain ⟨z,_,h⟩ := List.mem_map.mp e
  cases z with
  | engine i =>
    cases i with
    | command c =>
      simp only [record,Console.interface] at h
      cases h
      change Global.execute p c.source.tree c.source.raw c.request c.result (0 + c.ticks)
      rw [Nat.zero_add]
      exact c.run
    | instruction => cases h
  | entry u => cases u <;> cases h
  | _ => cases h

theorem present (f : Trace p) :
    ∀ B r a w, Console.Activity.command B r a w ∈ route f →
      ∃ k, Global.execute p B r a w k := by
  intro B r a w h
  obtain ⟨⟨_,k⟩,e,rfl⟩ := List.mem_map.mp h
  exact ⟨k,charged f.tape _ _ _ _ k e⟩

end
end FastLDMI.Gate.Recursive
