import Rank2.Reference.Solver
import Rank2.Uniform.Cost

/-! Use a formula expansion only when its certified cost is within
a quadratic budget. This data-independent choice can also be made
with other fixed multipliers. -/
set_option autoImplicit false
namespace Rank2.Reference
open Synth Polynomial

def limit (c n p m : ℕ) := c*(extent n p m)^2

def useSmall (c : ℕ) (f : Family) : Family := fun n p m full =>
  if meter n p m full ≤ limit c n p m then solve n p m full else f n p m full

noncomputable def peakBudget (c : ℕ) : ℕ[X] :=
  (X+C 1)*(C c*(C 1 + X + X + X)^2) + C 2

variable {n p m c : ℕ} {full : Bool}

theorem empty (a : Data n p m ℚ) (he : n = 0 ∨ p = 0) :
    ((solve n p m full).run bits a).peak = 0 := by
  have h : min n p = 0 := by omega
  rw [solve,prepare,h,scan,Plan.compile]
  exact Nat.eq_zero_of_le_zero (Normal.finish_ok _).2.2

theorem small_height (hle : meter n p m full ≤ limit c n p m)
    (a : Data n p m ℚ) :
    ((solve n p m full).run bits a).peak ≤ (peakBudget c).eval (inputLength a) := by
  by_cases he : n = 0 ∨ p = 0
  · rw [empty a he]; exact Nat.zero_le _
  obtain ⟨hn,hp,hm⟩ := dims_le a (by omega) (by omega)
  simp only [peakBudget,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  refine (height full a).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hle.trans ?_)) _)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold extent;omega) 2)

theorem small_work {ε : ℝ} (he : 0 < ε) (hle : meter n p m full ≤ limit c n p m) :
    (meter n p m full : ℝ) ≤
      c*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^((if full then 7/2 else 599/200)+ε)) := by
  have hn : (1:ℝ) ≤ extent n p m :=
    by exact_mod_cast (show 1 ≤ extent n p m by unfold extent;omega)
  have h := Nat.cast_le (α := ℝ) |>.mpr hle
  rw [limit,Nat.cast_mul,Nat.cast_pow,← Real.rpow_natCast] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hn (by norm_num;linarith)).trans
      (le_add_of_nonneg_right (by positivity))) (by positivity)

end Rank2.Reference
