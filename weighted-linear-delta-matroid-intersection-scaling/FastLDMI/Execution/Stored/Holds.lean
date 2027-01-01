import FastLDMI.Execution.Roster.Operand

/-! # Predicates on actual supplied operands propagate through setup and control -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {A X : Type}

open Listing

def Holds (F : X → Prop) (u : Listing.Script X) := ∀ x, Listing.Command.feed x ∈ u → F x

variable {F : X → Prop} {l k : Listing.Script X}

theorem Holds.aux {q : List Steps.Event} : Holds F (basic q) := by
  intro x h
  obtain ⟨_,_,e⟩ := List.mem_map.mp h
  cases e

theorem Holds.num (w : Steps.Evaluation A) : Holds F (numeric w) := Holds.aux

theorem Holds.argument {u : X} (h : F u) : Holds F (Listing.input u) := by
  intro v g
  have e : v = u := Listing.Command.feed.inj (List.mem_singleton.mp g)
  exact e.symm ▸ h

theorem Holds.next (u : Holds F l) (v : Holds F k) : Holds F (l ++ k) := by
  intro x h
  rcases List.mem_append.mp h with h | h
  · exact u _ h
  exact v _ h

theorem Holds.setup {G : Option X → Prop} (h : Holds F l)
    (z : G none) (u : ∀ x, F x → G (some x)) :
    Holds G (Listing.prepend l) := by
  intro y e
  simp only [Listing.prepend,List.mem_cons,Listing.Command.feed.injEq,
    reduceCtorEq,false_or] at e
  rcases e with rfl | d
  · exact z
  obtain ⟨x,a,b⟩ := List.mem_map.mp d
  cases x with
  | unit => cases b
  | feed x =>
    have t : some x = y := Listing.Command.feed.inj b
    rw [← t]
    exact u _ (h x a)

end
end FastLDMI.Saved
