import FastLDMI.Numeric.Dynamic.Boundary

/-!
# The digit bound from individual physical calls

Determinism identifies the timed execution with the unannotated one.
At most seven local allowances are needed in any one stage.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dynamic.Rules

open Scaling Machine Dispatch Dispatch.Engine

variable {t m fee u : ℕ} {I K X : Type} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}
    {C : Cache t m X} {z : Zone} {x y : Node t m X} {a : Clock} {P : Mask m}
    (rules : Rules E A b C u fee)




/-- Only a nonclosing upper stage can spend height. Its unit accepted
width is billed to strictly more than 128*M remaining terminals. -/
theorem expense_le {w : Window} {r : Route m} {e : Event}
    (h : E.Fact b w x y r e) : expense E.data.M w.zone r ≤ 2*e.bill.spent := by
  by_cases again : r = .again
  · subst r
    cases hi : w.zone.high with
    | false => simp [expense,rise,hi]
    | true =>
      have inside : w.zone.stay E.data.M w.initial (E.live y).card :=
        Classical.byContradiction (fun bad => by cases h.exit.mpr bad)
      have bound := inside.2.2.resolve_left (by simp [hi])
      obtain ⟨_,_,_,unit⟩ := h.high hi
      have rent := h.paid
      rw [unit rfl,Nat.mul_one] at rent
      simp only [expense,if_true,rise,hi,Bill.spent]
      omega
  · simp [expense,again]

def payment (s : E.System A b) (g : E.Good x A b) (fresh : C.clear x)
    (zero : C.height x = 0) (h : Rules E A b C u fee) : E.Payment A b x u (7*fee) where
  reserve := C.reserve
  active := C.active
  fresh := C.clear
  height := C.height
  picked := C.picked
  initial := by
    intro v a run _
    obtain ⟨out,h₀,k⟩ := h.fresh_align g fresh (by omega) run
    exact ⟨out,by omega,k.trans (Nat.mul_le_mul_right _ (by omega))⟩
  enter := by
    intro y v a n ready room pos run
    obtain ⟨on,h₀,k⟩ := h.enter_cost s n ready room pos run
    exact ⟨on,h₀,k.trans (Nat.mul_le_mul_right _ (by omega))⟩
  stage := by
    intro w y v r a e cur on room run _ old
    obtain ⟨v',r',a',e',work,_,fact,choice,keep,h₀,k⟩ := h.stage s cur on room
    obtain ⟨rfl,rfl,rfl⟩ := run.unique s.logic.deterministic work
    exact ⟨e',fact,choice,keep,h₀.trans (Nat.add_le_add_left (expense_le old) _),k⟩
  finish := by
    intro y v a r z n on room q run
    obtain ⟨ready,h₀,k⟩ := h.finish_cost s n on room q run
    exact ⟨ready,h₀,k.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)⟩

theorem account {α : ℕ} (s : E.System A b) (g : E.Good x A b) (fresh : C.clear x)
    (zero : C.height x = 0) (h : Rules E A b C u (α*E.n*E.data.M)) :
    Nonempty (E.Payment A b x u (7*α*E.n*E.data.M)) := by
  rw [Nat.mul_assoc 7 α E.n,Nat.mul_assoc 7]
  exact ⟨h.payment s g fresh zero⟩

end FastLDMI.Numeric.Dynamic.Rules
