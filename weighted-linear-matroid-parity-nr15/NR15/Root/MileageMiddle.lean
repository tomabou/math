import NR15.Root.MileageShort

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mileage
open NR53 Real Finset NR15.Root.Vault
open NR15.Root.Board.Phase
variable {R N G m q W a b t k i j w y d u r : ℕ} {ε z p : ℝ}

theorem sqrt_mix (h : (m:ℝ) ≤ 2*√(R:ℝ)+2*k) :
    √(m:ℝ) ≤ 2*√(√(R:ℝ))+2*k := by
  have z : √(m:ℝ) ≤ 2*√(√(R:ℝ))+2*√(k:ℝ) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,h.trans ?_⟩
    rw [add_sq,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith only [sqrt_nonneg (R:ℝ),Nat.cast_nonneg (α:=ℝ) k,
      show 0 ≤ √(√(R:ℝ))*√(k:ℝ) by positivity]
  exact z.trans (add_le_add_right (mul_le_mul_of_nonneg_left (sqrt_nat k) (by norm_num)) _)

namespace Scale
variable (s : Scale N R G ε)
include s

theorem middle_setup (p : G^5 < R) :
    (G:ℝ)*√(R:ℝ)*√(√(R:ℝ)) ≤ (R:ℝ)*√(G:ℝ) := by
  have d := square_root ((Nat.pow_le_pow_right s.rounds (by decide : 2 ≤ 5)).trans p.le)
  have t := mul_le_mul_of_nonneg_right (sqrt_le_sqrt d) (sqrt_nonneg (√(R:ℝ)))
  rw [mul_self_sqrt (by positivity)] at t
  have v := mul_le_mul_of_nonneg_left t (show 0 ≤ √(R:ℝ)*√(G:ℝ) by positivity)
  convert v using 1
  · rw [show √(R:ℝ)*√(G:ℝ)*(√(G:ℝ)*√(√(R:ℝ))) =
      (√(G:ℝ)*√(G:ℝ))*√(R:ℝ)*√(√(R:ℝ)) by ring,mul_self_sqrt (by positivity)]
  rw [mul_right_comm,mul_self_sqrt (by positivity)]

theorem effort_middle (p : G^5 < R) (w : q^2 ≤ R)
    (h : (m:ℝ) ≤ 2*√(R:ℝ)+2*k) :
    (G:ℝ)*effort R m q ≤ 6*((R:ℝ)*√(G:ℝ)+√(R:ℝ)*G*k) := by
  have y := mul_le_mul (square_root w) (sqrt_mix h) (by positivity) (by positivity)
  have e := mul_le_mul_of_nonneg_left h (sqrt_nonneg (√(R:ℝ)))
  have z := mul_le_mul_of_nonneg_left s.rt (sqrt_nonneg (R:ℝ))
  have b := mul_le_mul_of_nonneg_right s.rs (Nat.cast_nonneg (α:=ℝ) k)
  have u := mul_le_mul_of_nonneg_right (sqrt_quarter R) (Nat.cast_nonneg (α:=ℝ) k)
  have v : effort R m q ≤ 6*(√(R:ℝ)*√(√(R:ℝ))+√(R:ℝ)*k) := by
    unfold effort draw
    linarith only [h,z,y,b,e,u]
  linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) G),s.middle_setup p]

end Scale

end NR15.Root.Mileage
