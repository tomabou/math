import NR53.FastProduct

/-! A finite menu of rectangular multiplication formulas for each fixed precision. The exponents interpolate between the thin and square shapes. -/
set_option autoImplicit false
noncomputable section
namespace NR53
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {s δ : ℝ}
variable {m n b k j : ℕ}

open OAI.LinearAlgebra.MatrixExponent
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)
namespace Formula

private theorem sidePower (q k : ℕ) : Integral.side q k = q^k := by
  rw [Integral.side,Rectangle.side,Real.rpow_natCast,← Nat.cast_pow,Nat.ceil_natCast]

private theorem interpolation {x y : ℝ} (p : 0 < x) (z : 0 ≤ y) (le : y ≤ x) :
    U (2*x) (2*x) (x+y) ≤ 2*x*(2+y/(4*x)) := by
  have a : x+y ≤ 2*x := by linarith
  have c : 0 < x+y := by linarith
  rw [U,min_self,ite_eq_left a,benchmark,
    show (2*x+2*x)*(x+y)-2*x*(2*x)=4*x*y by ring,max_eq_left (by positivity)]
  have e : (4*x*y)^2/(4*(2*x)*(2*x)*(x+y)) = y^2/(x+y) := by
    field_simp
    ring
  rw [e,show 2*x*(2+y/(4*x))=2*x+2*x+y/2 by field_simp;ring]
  exact add_le_add_right (by rw [div_le_div_iff₀ c (by norm_num : (0:ℝ)<2)];nlinarith) _

theorem inter_product (F : Type) [Field F] [DecidableEq F] (p : 0 < k) (le : j ≤ k)
    (pos : 0 < δ) : ProductSpec F (2+δ+j/(4*(k:ℝ)))
      (fun n b => b^(2*k) ≤ n^(k+j)) := by
  have pk : (0:ℝ) < k := by exact_mod_cast p
  have pn : 0 < 2*k := by omega
  have lt : U (↑(2*k:ℕ)) (↑(2*k:ℕ)) (↑(k+j:ℕ)) <
      ((2*k:ℕ):ℝ)*(2+δ+j/(4*(k:ℝ))) := by
    push_cast
    exact (interpolation pk (Nat.cast_nonneg j) (by exact_mod_cast le)).trans_lt
      (mul_lt_mul_of_pos_left (by linarith) (by positivity))
  obtain ⟨h,i,r,t,R,hh,hi,hj,hk,hr,rank⟩ :=
    Integral.witness (by positivity) (by positivity) (by positivity) lt
  rw [sidePower] at hi hj hk
  rw [Real.rpow_natCast_mul (by positivity),← Nat.cast_pow] at rank
  obtain ⟨f⟩ := restrict_integral (F:=F) hi hj hk hr
  have hq : 2 ≤ h^(2*k) := hh.trans (Nat.le_self_pow pn.ne' _)
  have hp : 0 < h := by omega
  have a : k+j ≤ 2*k := by omega
  refine f.all_sizes hq (pow_pos hp _) (Nat.pow_le_pow_right hp a)
    (le_add_of_le_of_nonneg (by linarith) (by positivity)) rank _ ?_
  intro n b hn thin
  refine ⟨(Nat.pow_le_pow_iff_left pn.ne').mp (thin.trans (Nat.pow_le_pow_right hn a)),
    (Nat.pow_le_pow_iff_left pn.ne').mp (thin.trans ?_)⟩
  refine (Nat.pow_le_pow_left (Nat.le_pow_clog hq n) (k+j)).trans_eq ?_
  simp only [← pow_mul]
  congr 1
  ring

end Formula

end NR53
