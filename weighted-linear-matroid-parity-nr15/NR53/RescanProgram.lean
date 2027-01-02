import NR53.RescanNext
import NR53.RescanMask
import NR53.RescanPaint
import NR53.RescanWatch

/-! An observation clears the visible mismatch and pays for the current radius. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}

section
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
open NR53.Interval.Restarting
variable {c : Fin a.1.2 → ℤ} {n : ℕ}

theorem clean (b : observeNow a y = true) :
    mismatch (selected a y) (chosen a.1.2 (fresh a y)) (visible a) = 0 ∧
    radius a ≤ coins (changes a y) := by
  have h := b
  simp only [observeNow,Bool.and_eq_true,decide_eq_true_eq] at h
  have x : (align (selected a y) (marked a) (visible a)) ∩ visible a =
      selected a y ∩ visible a := by
    ext i
    simp [align]
    tauto
  rw [fresh,ite_eq_left b,paint_correct,mismatch,x,distance_self,triggered h.1 h.2]
  exact ⟨rfl,h.2⟩

end

end NR53.Branched.Rescan
