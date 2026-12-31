import Rank2.Resize.Algorithm

/-! Constants are independent of the three dimensions and the field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Resize
open UniformMM RightBasis
variable {C : ℕ} {B : Config} {D E s t : ℝ}

theorem front_nonneg (s : ℝ) (n p m : ℕ) : 0 ≤ front s n p m := by
  unfold front
  positivity

theorem core_extent (hs : 0 ≤ s) (d : ℕ) :
    (extent (4*d) (4*d) d:ℝ)^s ≤ 9^s * (width d:ℝ)^s := by
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast (show extent (4*d) (4*d) d ≤ 9*width d by unfold extent width;omega)) hs

theorem width_power (h : s ≤ t) (m : ℕ) : (width m:ℝ)^s ≤ (width m:ℝ)^t :=
  Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ width m by unfold width;omega)) h

theorem front_mono (h : s ≤ t) (n p m : ℕ) : front s n p m ≤ front t n p m :=
  add_le_add (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ extent n p m by unfold extent;omega)) h)
    (mul_le_mul_of_nonneg_left (width_power (by linarith : s-1 ≤ t-1) _) (by positivity))

theorem combined {X Y x y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    X*x+Y*y ≤ (X+Y)*(y+x) := by
  linarith only [mul_nonneg hX hy,mul_nonneg hY hx]

theorem Valid.pay (hv : Valid B C D E s) {full : Bool} {f : Core} {F G : ℕ → ℝ}
    (hf : Rated f full F) {A : ℝ} (ha : 0 < A)
    (hh : ∀ d, F d ≤ A * G d) (hp : ∀ d, 0 ≤ G d) (hst : s ≤ t) :
    Verified (applyCore B f) full (fun n p m =>
      (A+factor D E s)*(front t n p m + G (size n p m))) := by
  refine hv.verify hf fun n p m => ?_
  exact (add_le_add (hh _) (mul_le_mul_of_nonneg_left (front_mono hst n p m)
    hv.factor_pos.le)).trans (combined ha.le hv.factor_pos.le (hp _) (front_nonneg ..))

end Rank2.Resize

