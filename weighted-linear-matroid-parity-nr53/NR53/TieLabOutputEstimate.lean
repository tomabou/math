import NR53.TieLabOutputBudget

/-! Absorb one logarithmic read reserve into the existing time predicate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Flow
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ}

open Branched.SweepDigits Represent

theorem publication_within {C d W t : ℕ} {x : Input F}
    (a : 0 < ε) (h : x.bounded W)
    (u : (t:ℝ) ≤ C*(totalTime (Phase.total ε d) x*(1+(laneCap x:ℝ)))) :
    Within ε (5*(C*22000021)+1) (d+1+1) x.rows x.pairs W t := by
  have b := Phase.total_budget F a d
  unfold NR53.totalTime onActive at u
  by_cases w : 0 < x.rows ∧ 0 < x.pairs
  · rw [dite_eq_left w] at u
    apply Phase.fits ⟨x,w⟩ h
    refine u.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (lane_cap_scale ⟨x,w⟩) (b.nonneg _)) (Nat.cast_nonneg C)).trans_eq ?_)
    rw [extra_log]
    push_cast
    ring
  · rw [dite_eq_right w,laneCap,dite_eq_right w] at u
    rw [Within,ite_eq_left (show x.rows = 0 ∨ x.pairs = 0 by omega)]
    have z : (t:ℝ) ≤ C*3 := by norm_num at u; linarith only [u]
    have : t ≤ C*3 := by exact_mod_cast z
    omega

end NR53.Flow
