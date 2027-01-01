import FastLDMI.Blocking.Pipe.Scalar.LagSpec
import FastLDMI.MM.Main

/-! DP6. Bound the rectangular benchmark directly on both sides of the middle exponent. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open OAI.LinearAlgebra.MatrixExponent Finset
noncomputable section
namespace Curve
variable {a b c d r j : ℝ}

theorem leftWing (p : 0 < c) (l : c ≤ b) (u : b ≤ 2*c) :
    Rectangle.U (2*c) b c ≤ 2*c+b+(2*c-b)/4 := by
  have q : 0 < b := p.trans_le l
  have h : 0 ≤ 2*c-b := by linarith
  rw [Rectangle.U,if_pos (le_min (by linarith) l),Rectangle.benchmark]
  rw [show (2*c+b)*c-2*c*b=c*(2*c-b) by ring,max_eq_left (mul_nonneg p.le h)]
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by positivity)]
  have e : (2*c-b)^2 ≤ 2*b*(2*c-b) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) h
  calc
    _ = c^2*(2*c-b)^2 := mul_pow .. 
    _ ≤ c^2*(2*b*(2*c-b)) := mul_le_mul_of_nonneg_left e (sq_nonneg _)
    _ = _ := by ring

theorem midWing (p : 0 < c) (l : 2*c ≤ 3*b) (u : b < c) :
    Rectangle.U (2*c) b c ≤ 2*c+b+(2*c-b)/4 := by
  have q : 0 < b := by linarith
  have h : 0 ≤ 3*b-2*c := by linarith
  rw [Rectangle.U,if_neg (not_le.mpr (lt_of_le_of_lt (min_le_right _ _) u)),
    if_neg (by linarith : ¬ 2*c ≤ b),Rectangle.benchmark]
  rw [show (c+2*c)*b-c*(2*c)=c*(3*b-2*c) by ring,max_eq_left (mul_nonneg p.le h)]
  rw [show 2*c+b+(2*c-b)/4 = c+2*c+(3*b-2*c)/4 by ring]
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by positivity)]
  have e : (3*b-2*c)^2 ≤ 2*b*(3*b-2*c) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) h
  calc
    _ = c^2*(3*b-2*c)^2 := mul_pow ..
    _ ≤ c^2*(2*b*(3*b-2*c)) := mul_le_mul_of_nonneg_left e (sq_nonneg _)
    _ = _ := by ring

theorem rightWing (p : 0 < c) (h : 3*b ≤ 2*c) :
    Rectangle.U (2*c) b c = 3*c := by
  have u : b < c := by linarith
  rw [Rectangle.U,if_neg (not_le.mpr (lt_of_le_of_lt (min_le_right _ _) u)),
    if_neg (by linarith : ¬ 2*c ≤ b),Rectangle.benchmark]
  rw [show (c+2*c)*b-c*(2*c)=c*(3*b-2*c) by ring,
    max_eq_right (mul_nonpos_of_nonneg_of_nonpos p.le (by linarith)),zero_pow (by decide),zero_div]
  ring

theorem dp6_real (p : 0 < r) (g : 0 ≤ j) (u : j ≤ 3*r) :
    let d := min (2*j) (3*r-j)
    let b := 12*r-4*j-2*d
    Rectangle.U (12*r) b (6*r) ≤ 12*r+b+2*j := by
  dsimp only
  rw [show 12*r=2*(6*r) by ring]
  rcases le_total (2*j) (3*r-j) with t|t
  · rw [min_eq_left t]
    rcases le_or_gt (6*r) (2*(6*r)-4*j-2*(2*j)) with x|x
    · exact (leftWing (by linarith) x (by linarith)).trans (by linarith)
    exact (midWing (by linarith) (by linarith) x).trans (by linarith)
  rw [min_eq_right t,rightWing (by linarith) (by linarith)]
  linarith

end Curve

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
