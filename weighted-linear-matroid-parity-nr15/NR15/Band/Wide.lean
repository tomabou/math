import NR15.Band.Plot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Band


open NR53 Real NR15.Root
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {N R G W i j k h L m n r a b c v w : ℕ} {g l z η x y p ε δ τ ρ : ℝ}


def ell (g : ℝ) := if g ≤ 1/3 then g/2 else (1-g)/4

theorem wide (f : 0 ≤ g) (t : g ≤ 1) : Plot g (ell g) (1/2) (g/2) := by
  unfold ell
  split
  · next h =>
      have v := mix point₀ point₁ (show 0 ≤ 1 - 3*g by linarith)
        (show 0 ≤ 3*g by linarith) (by ring)
      convert v using 1 <;> ring
  next h =>
    have v := mix point₁ point₂ (show 0 ≤ 3*(1-g)/2 by linarith)
      (show 0 ≤ (3*g-1)/2 by linarith) (by ring)
    convert v using 1 <;> ring

theorem square : U 1 1 (1/2) ≤ 2 := by norm_num [U,benchmark,min_def,max_def]

theorem tall (h : 1/2 ≤ z) :
    U 1 1 z ≤ 3/2+z := by
  have e : U 0 0 1 ≤ 1 := by norm_num [U,benchmark,min_def,max_def]
  have d := Short.triangle (by norm_num : (0:ℝ) ≤ 1) (sub_nonneg.mpr h) (le_refl 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) square e e
  convert d using 2 <;> first | rfl | unfold Short.blend; ring

theorem Plot.bounds (v : Plot g l z η) :
    g ≤ 1 ∧ l ≤ 1/2 ∧ 0 ≤ g+2*l ∧ 0 ≤ g+l ∧ g+l ≤ 1 := by
  have := v.ge
  have := v.split
  have := v.cap
  constructor <;> [linarith;constructor <;> [linarith;constructor <;> [linarith;constructor <;> linarith]]]

theorem pow_link (a : 1 < R) (b : 0 < G) :
    Short.level R G ≤ 1/3 ↔ G^3 ≤ R := by
  have h := Short.radix a
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<3),← rpow_le_rpow_left_iff h,rpow_one,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_mul_natCast (by positivity),
    Short.pow_level a b]
  norm_cast

theorem level_le (a : 1 < R) (b : 0 < G) (c : G ≤ R) : Short.level R G ≤ 1 := by
  rw [← rpow_le_rpow_left_iff (Short.radix a),rpow_one,Short.pow_level a b]
  exact_mod_cast c


end NR15.Band
