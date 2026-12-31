import NR53.LaneReducedHeight

/-! The output loop pays every outstanding scalar lookup and still fits the active budget. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Flow
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ}

theorem charged_publication {T : ℝ} {n t r C D q : ℕ}
    (a : 1 ≤ T) (w : (n:ℝ) ≤ T) (u : r ≤ D*q)
    (h : (t:ℝ) ≤ C*T*(1+((D*q:ℕ):ℝ))) :
    ((t+(8+n*(r+4)):ℕ):ℝ) ≤ (( (C+12)*(D+1):ℕ):ℝ) * (T * (1+(q:ℝ))) := by
  have p : 0 ≤ T := zero_le_one.trans a
  have b : 1 ≤ T*(1+((D*q:ℕ):ℝ)) := one_le_mul_of_one_le_of_one_le a (le_add_of_nonneg_right (by positivity))
  have v : (r:ℝ)+4 ≤ 4*(1+((D*q:ℕ):ℝ)) := by
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr u,Nat.cast_nonneg (α:=ℝ) (D*q)]
  have z := mul_le_mul w v (by positivity) p
  have d : 1+((D*q:ℕ):ℝ) ≤ ((D+1:ℕ):ℝ)*(1+(q:ℝ)) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) D,Nat.cast_nonneg (α:=ℝ) q]
  refine le_trans (b:=((C+12:ℕ):ℝ)*T*(1+((D*q:ℕ):ℝ))) ?_ ?_
  · simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul] at *
    linarith only [b,h,z]
  rw [Nat.cast_mul (C+12) (D+1)]
  apply (mul_le_mul_of_nonneg_left d
    (show 0 ≤ ((C+12:ℕ):ℝ) * T by positivity)).trans_eq
  ring

end NR53.Flow
