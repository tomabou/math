import FastLDMI.Blocking.Pipe.Scalar.Curve6

/-! DP7. Bound one pointer batch, including the zero-size exponent endpoints. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open OAI.LinearAlgebra.MatrixExponent Finset
noncomputable section
namespace Curve
variable {a b c d r j : ℝ}

theorem firstArc (p : 0 < c) (g : 0 ≤ j) (h : 6*j ≤ c) :
    let a := 2*c-4*j
    let b := 2*c-6*j
    Rectangle.U a b c ≤ a+b+2*j := by
  intro a b
  have e : c ≤ b := by unfold b;linarith
  have f : b ≤ a := by unfold a b;linarith
  have v : 0 < b := p.trans_le e
  have w : 0 < a := v.trans_le f
  rw [Rectangle.U,if_pos (le_min (e.trans f) e),Rectangle.benchmark]
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by positivity)]
  have z : max ((a+b)*c-a*b) 0 ≤ 5*a*j := by
    refine max_le ?_ (by positivity)
    rw [show (a+b)*c-a*b = 3*a*j+2*b*j by unfold a b;ring]
    linarith [mul_le_mul_of_nonneg_right f g]
  have y : 25*j*a ≤ 8*c*b := by
    have x : a ≤ 3*b/2 := by unfold a b;linarith
    linarith [mul_le_mul_of_nonneg_left x g,mul_le_mul_of_nonneg_right h v.le,
      mul_nonneg g v.le]
  calc
    _ ≤ (5*a*j)^2 := pow_le_pow_left₀ (le_max_right _ _) z _
    _ = a*j*(25*j*a) := by ring
    _ ≤ a*j*(8*c*b) := mul_le_mul_of_nonneg_left y (by positivity)
    _ = _ := by ring

theorem secondArc (p : 0 < c) (v : 0 ≤ d) (h : 3*d ≤ c) :
    Rectangle.U (4*d) (3*d) c ≤ 4*d+c+d := by
  by_cases h₀ : d = 0
  · subst d
    simp [Rectangle.U,Rectangle.benchmark,p,not_le.mpr p]
  have y : 0 < d := lt_of_le_of_ne v (Ne.symm h₀)
  rcases h.eq_or_lt with rfl|lt
  · rw [Rectangle.U,if_pos (le_min (by linarith) le_rfl),Rectangle.benchmark]
    rw [show (4*d+3*d)*(3*d)-(4*d)*(3*d) = 9*d^2 by ring,max_eq_left (by positivity)]
    apply add_le_add le_rfl
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [show 0 ≤ d^4 by positivity]
  rw [Rectangle.U,if_neg (not_le.mpr (lt_of_le_of_lt (min_le_right _ _) lt)),
    if_neg (by linarith : ¬ 4*d ≤ 3*d),Rectangle.benchmark,add_comm c (4*d)]
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by positivity)]
  have z : max ((4*d+c)*(3*d)-c*(4*d)) 0 ≤ 12*d^2 :=
    max_le (by nlinarith [mul_nonneg p.le v]) (by positivity)
  calc
    _ ≤ (12*d^2)^2 := pow_le_pow_left₀ (le_max_right _ _) z _
    _ = 48*d^3*(3*d) := by ring
    _ ≤ 48*d^3*c := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem dp7_real (p : 0 < r) (g : 0 ≤ j) (u : j ≤ 3*r) :
    let d := min (2*j) (3*r-j)
    let a := 12*r-4*j
    Rectangle.U a (a-d) (6*r) ≤ 24*r-6*j-d := by
  dsimp only
  rcases le_total (2*j) (3*r-j) with t|t
  · rw [min_eq_left t,show 12*r-4*j=2*(6*r)-4*j by ring,
      show 2*(6*r)-4*j-2*j=2*(6*r)-6*j by ring]
    exact (firstArc (by linarith : 0 < 6*r) g (by linarith)).trans (by linarith)
  rw [min_eq_right t,show 12*r-4*j=4*(3*r-j) by ring,
    show 4*(3*r-j)-(3*r-j)=3*(3*r-j) by ring]
  exact (secondArc (by linarith : 0 < 6*r)
    (by linarith : 0 ≤ 3*r-j) (by linarith)).trans (by linarith)

end Curve

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
