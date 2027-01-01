import FastLDMI.Platter.Grid

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global
noncomputable section
variable {K : Type} [Field K]
    {N M R γ b c t n f : ℕ} {ε : ℝ}

open OAI.LinearAlgebra.MatrixExponent
namespace Grid
variable {r w : ℕ} {x : ℝ}

structure Eligible (N b w : ℕ) : Prop where
  positive : 0 < b
  fits : b ≤ N
  lower : N^7 ≤ w^80
  scale : b^2 ≤ N*w^2

namespace Eligible
variable (d : Eligible N b w)
include d

theorem pos : 0 < N := d.positive.trans_le d.fits
theorem width : 0 < w := Nat.pos_of_ne_zero fun z => by
  have := d.lower
  rw [z,zero_pow (by decide : 80 ≠ 0)] at this
  exact (pow_pos d.pos 7).not_ge this

theorem first : (N:ℝ)^(7/80:ℝ) ≤ w := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 80 ≠ 0),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num
  exact_mod_cast d.lower

theorem second : (N:ℝ)^(1/2:ℝ)*b ≤ N*(w:ℝ) := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0),mul_pow,mul_pow,
    ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num
  rw [sq (N:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast d.scale) (by positivity)

theorem estimate (t : 0 ≤ x) (u : x ≤ 1) (p : 0 < ε)
    (q : (N:ℝ)^x ≤ b*(N:ℝ)^(ε/4)) :
    (N:ℝ)^(Rectangle.U 1 x x + ε/2) ≤ (N:ℝ)^ε*N*b*w := by
  have m : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from d.pos)
  have z : 0 < (N:ℝ) := by linarith
  rcases le_total (1+x+7/80) (1/2+2*x) with l|l
  · have v := (curve t u).trans (max_eq_right l).le
    calc
      _ ≤ (N:ℝ)^(1/2+2*x+ε/2) := Real.rpow_le_rpow_of_exponent_le m (by linarith)
      _ = (N:ℝ)^(1/2:ℝ)*((N:ℝ)^x)^2*(N:ℝ)^(ε/2) := by
        rw [Real.rpow_add z,Real.rpow_add z,mul_comm (2:ℝ) x,Real.rpow_mul z.le,Real.rpow_two]
      _ ≤ (N:ℝ)^(1/2:ℝ)*(b*(N:ℝ)^(ε/4))^2*(N:ℝ)^(ε/2) := by gcongr
      _ = ((N:ℝ)^(1/2:ℝ)*b)*b*(N:ℝ)^ε := by
        rw [mul_pow,← Real.rpow_mul_natCast z.le,show ε/4*(↑(2:ℕ):ℝ) = ε/2 by norm_num; ring]
        rw [show (N:ℝ)^ε = (N:ℝ)^(ε/2)*(N:ℝ)^(ε/2) by rw [← Real.rpow_add z]; ring_nf]
        ring
      _ ≤ ((N:ℝ)*w)*b*(N:ℝ)^ε := by gcongr ?_ * _ * _; exact d.second
      _ = _ := by ring
  have v := (curve t u).trans (max_eq_left l).le
  calc
    _ ≤ (N:ℝ)^(1+x+7/80+3*ε/4) := Real.rpow_le_rpow_of_exponent_le m (by linarith)
    _ = (N:ℝ)*(N:ℝ)^x*(N:ℝ)^(7/80:ℝ)*(N:ℝ)^(3*ε/4) := by
      rw [Real.rpow_add z,Real.rpow_add z,Real.rpow_add z,Real.rpow_one]
    _ ≤ (N:ℝ)*(b*(N:ℝ)^(ε/4))*w*(N:ℝ)^(3*ε/4) := by gcongr; exact d.first
    _ = _ := by
      rw [show (N:ℝ)^ε = (N:ℝ)^(ε/4)*(N:ℝ)^(3*ε/4) by rw [← Real.rpow_add z]; ring_nf]
      ring

end Eligible
end Grid

end
end FastLDMI.Platter
