import NR15.Exception.Base

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Kernel

open NR53 NR15.Compact NR15.Scatter Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M i j e : ℕ}
  {A B X Y V : Grid F} {p : Mem ℕ} {D : Directory}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
  {r₀ l₀ N₀ H₀ b₀ k₀ s₀ t₀ : ι → ℕ} {p₀ : ι → Mem ℕ}
  {A₀ X₀ Y₀ : ι → Grid F} {D₀ : ι → Directory}


open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)

private theorem two_cases (b k : ℕ) :
    U 2 (small b k) 1 = (if k ^ 8 ≤ b then 3 else 3+1/8) ∧
    U 2 1 (small b k) = (if k ^ 8 ≤ b then 3 else 3+1/8) := by
  unfold small
  split <;> norm_num [U,benchmark,min_def,max_def]

namespace Bounds

variable (z : Bounds N H b k r l s)
include z

theorem pays_eighth (h : b < k^8) : (scale b:ℝ) ^ (1/8:ℝ) ≤ 8*k := by
  have e : scale b ≤ (8*k)^8 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ h.le
  have u : (scale b:ℝ) ≤ ((8:ℝ)*k)^8 := by exact_mod_cast e
  have v := Real.rpow_le_rpow (by positivity) u (by norm_num : (0:ℝ) ≤ 1/8)
  rw [← Real.rpow_natCast_mul (by positivity),show ((8:ℕ):ℝ)*(1/8) = 1 by norm_num,
    Real.rpow_one] at v
  exact v

theorem cap_fee (δ : ℝ) :
    (scale b:ℝ)^(U 2 (small b k) 1 + δ) ≤ fee δ b k ∧
    (scale b:ℝ)^(U 2 1 (small b k) + δ) ≤ fee δ b k := by
  rw [(two_cases b k).1,(two_cases b k).2,and_self,fee]
  have w : 0 < (scale b:ℝ) := by exact_mod_cast z.base
  rw [Real.rpow_add w]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have w₁ : (scale b:ℝ) ^ (3:ℝ) = (scale b:ℝ)^3 := by norm_num
  split
  · rw [w₁]
    have k₁ : (1:ℝ) ≤ k := Nat.one_le_cast.mpr z.marks
    exact le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 8)) (le_mul_of_one_le_right (by positivity) k₁)
  next h =>
    rw [Real.rpow_add w,w₁]
    calc
      _ ≤ (scale b:ℝ)^3 * (8*k) := by gcongr; exact z.pays_eighth (lt_of_not_ge h)
      _ = _ := by ring

theorem log_fee (d : 0 ≤ δ) : (logFactor (scale b):ℝ) ≤ fee δ b k := by
  have e : (1:ℝ) ≤ scale b := Nat.one_le_cast.mpr z.base
  have p := Real.one_le_rpow e d
  have t := Nat.log_le_self 2 (scale b + 2)
  have h : logFactor (scale b) ≤ 8 * (scale b)^3 * k := by
    have w : scale b ≤ (scale b)^3 := Nat.le_self_pow (by decide) _
    have := z.base
    apply le_trans t
    exact (show scale b + 2 ≤ 8 * scale b ^ 3 by omega).trans
      (Nat.le_mul_of_pos_right _ z.marks)
  refine le_trans (b:=(8:ℝ)*(scale b:ℝ)^3*k) (by exact_mod_cast h) ?_
  exact le_mul_of_one_le_right (by positivity) p

end Bounds


end NR15.Exception.Kernel
