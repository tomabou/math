import FastLDMI.Execution.Control.CoarseBound
import FastLDMI.Blocking.Pipe.Tree.ScaleBounds

/-! The capacity bounds the scans, level count and all grid widths. It is bounded above by an explicit quadratic in the padded input length with fixed precision. -/

namespace FastLDMI.Steps.Arithmetic
open MM Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Tree
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x p : ℕ}

open Format

def capacity (r p : ℕ) := (scale r p)^(12*r)
def ceiling (r p : ℕ) := (amplify r * (p+1))^2

theorem capacity_quadratic (h : 0 < r) (p : ℕ) : capacity r p ≤ ceiling r p := by
  have a : scale r p ≤ amplify r * (p+1) :=
    (Nat.le_self_pow (by omega : 12*r-1 ≠ 0) _).trans (scale_power h p)
  exact (scale_bounds h p).2.trans (by rw [ceiling,pow_two];exact Nat.mul_le_mul_left _ a)

theorem scale_margin (h : 0 < r) (p : ℕ) :
    2^(12*r) * target r p ≤ capacity r p := by
  rw [capacity,scale,mul_pow]
  apply Nat.mul_le_mul_left
  have c : 0 < target r p := (by unfold target;positivity)
  exact (Curve.coarse_final (by omega : 0 < 12*r) c).2.1

theorem precision_bound (_h : 0 < r) (p : ℕ) :
    12*r ≤ target r p := by
  have q : 0 < (initBase r p).value := (Curve.coarse_spec ..).1
  have w := Nat.le_mul_of_pos_right (12*r) q
  unfold target
  exact (w.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem scale_room (h : 0 < r) (p : ℕ) :
    8*(p+1) ≤ target r p ∧ target r p ≤ capacity r p ∧
    12*r ≤ capacity r p ∧ scale r p ≤ capacity r p :=
  ⟨(target_low h p).1,(scale_bounds h p).1,
    (precision_bound h p).trans (scale_bounds h p).1,Nat.le_self_pow (by omega) _⟩

end FastLDMI.Steps.Arithmetic
