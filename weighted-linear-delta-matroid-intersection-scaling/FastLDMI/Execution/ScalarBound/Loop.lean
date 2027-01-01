import FastLDMI.Execution.ScalarBound.Limits

/-! # All addresses of a table or predicate loop are within range -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

theorem empty : clean m b [] := by simp [clean]

theorem receipt {Z : Type} (mode : Mode B Z) (i : Fin m) (z : Z) (v : B) :
    permits m b (mode.receipt i.val z v) := by
  cases mode <;> exact i.isLt

theorem visited {Z : Type} {mode : Mode B Z} {p : Fin m → Local B}
    {is : List (Fin m)} {s z : Z} {l : List Op}
    (w : Visits mode p is s z l) (h : ∀ i, clean m b (p i).log) :
    clean m b l := by
  induction w with
  | stop => exact (cons.mpr ⟨rfl,cons.mpr ⟨trivial,empty⟩⟩)
  | next i s _ ih =>
    rw [append,append,append,cons,cons,cons,cons]
    exact ⟨⟨⟨⟨i.isLt,i.isLt,empty⟩,h i⟩,receipt mode i s _,i.isLt,empty⟩,ih⟩

theorem loop_tab {p : Fin m → Local B} (h : ∀ i, clean m b (p i).log) :
    clean m b (tabulate p).log := by
  exact append.mpr ⟨cons.mpr ⟨rfl,cons.mpr ⟨trivial,empty⟩⟩,visited (all_visits .tab p _) h⟩

theorem loop_all {p : Fin m → Local Bool} (h : ∀ i, clean m b (p i).log) :
    clean m b (scan p).log := by
  exact append.mpr ⟨cons.mpr ⟨rfl,cons.mpr ⟨trivial,empty⟩⟩,visited (all_visits .all p _) h⟩

end FastLDMI.Scaling.ScalarBound

