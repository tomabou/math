import FastLDMI.Audit.CallTree.Wire

/-! # Transport of primitive instructions and command derivations

The command interface can be widened, leaving the views and numerical
parameters unchanged. This map preserves each operand, reply and tick.
-/

namespace FastLDMI.Gate.Route
open Numeric Numeric.Dispatch Numeric.Machine CallTree
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3800
set_option maxHeartbeats 270000
set_option linter.unusedSectionVars false

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
    {F : Operation (Fin t) (Fin m) X}
    {x y : Node t m X} {i : Log E} {z : Zone} {P : Mask m}
    {ind : Bool} {c : Option ℕ} {d : Fin m → ℕ}
    {r : Numeric.Dispatch.Route m} {w : Window} {j : Choice}

abbrev swap (E : Engine t m I K X) (F : Operation (Fin t) (Fin m) X) : Engine t m I K X :=
  {E with op := F}

structure Widen (E : Engine t m I K X) (F : Operation (Fin t) (Fin m) X) : Prop where
  run : ∀ {x a y k}, E.call x a y k → (swap E F).call x a y k

namespace Widen
variable (h : Widen E F)

def item : Item E → Item (swap E F)
  | .instruction a => .instruction a
  | .command v => .command ⟨v.source,v.request,v.result,v.ticks,h.run v.run⟩

theorem instructions_map (a : List Steps.Event) :
    (instructions E a).map h.item = instructions (swap E F) a := by
  rw [instructions,List.map_map]
  rfl

theorem operations_map (a : Steps.Evaluation A) :
    (operations E a).map h.item = operations (swap E F) a := h.instructions_map a.events

theorem issue_map {a y k} (u : E.call x a y k) :
    (issue u).map h.item = issue (h.run u) := by
  rw [issue,List.map_append,h.instructions_map]
  rfl

theorem tally_map (l : Log E) : tally (l.map h.item) = tally l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,tally,tally,ih]
    cases a <;> rfl

theorem align (a : Align E x y i) : Align (swap E F) x y (i.map h.item) := by
  cases a with
  | go p =>
    simp only [alignPre,List.map_append,h.instructions_map,h.operations_map,h.issue_map]
    exact .go (h.run p)

theorem ask (a : Ask E P ind c x y d i) : Ask (swap E F) P ind c x y d (i.map h.item) := by
  cases a with
  | go p =>
    simp only [askPre,List.map_append,h.instructions_map,h.operations_map,h.issue_map]
    exact .go (h.run p)

theorem up (a : Up E P ind d x y i) : Up (swap E F) P ind d x y (i.map h.item) := by
  cases a with
  | go p =>
    simp only [upPre,List.map_append,h.instructions_map,h.operations_map,h.issue_map]
    exact .go (h.run p)

end Widen

end FastLDMI.Gate.Route
