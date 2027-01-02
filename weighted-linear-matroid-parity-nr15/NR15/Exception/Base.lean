import NR15.Exception.Choice

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Kernel

open NR53 NR15.Compact NR15.Scatter Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M i j e : ℕ}
  {A B X Y V : Grid F} {p : Mem ℕ} {D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {r₀ l₀ N₀ H₀ b₀ k₀ s₀ t₀ : ι → ℕ} {p₀ : ι → Mem ℕ}
  {A₀ X₀ Y₀ : ι → Grid F} {D₀ : ι → Directory}


def scale (b : ℕ) := 16777216*b
def small (b k : ℕ) : ℝ := if k^8 ≤ b then 1/2 else 1
def fee (δ : ℝ) (b k : ℕ) := (8:ℝ)*(scale b:ℝ)^3*k*(scale b:ℝ)^δ
def unitFee (δ : ℝ) := (8:ℝ)*16777216^3*(16777216:ℝ)^δ
def bill (δ : ℝ) (N H b k : ℕ) := (((H*H:ℕ):ℝ)^δ)*N*b*k

theorem small_pos (b k : ℕ) : 0 ≤ small b k := by unfold small; split <;> norm_num
theorem small_limit (b k : ℕ) : small b k ≤ (2:ℕ) := by unfold small; split <;> norm_num

namespace Bounds

variable (z : Bounds N H b k r l s)
include z

theorem square : b*b ≤ N := (Nat.mul_le_mul z.limit z.limit).trans z.cap

theorem base : 1 ≤ scale b := by
  have := z.pos
  unfold scale
  omega

theorem high : (s:ℝ) ≤ (scale b:ℝ) ^ (1:ℝ) := by
  rw [Real.rpow_one]
  exact_mod_cast z.steps.trans (Nat.mul_le_mul_right b (by norm_num : 6 ≤ 16777216))

theorem long : ((b*b:ℕ):ℝ) ≤ (scale b:ℝ) ^ (2:ℝ) := by
  norm_num [sq]
  have e : (b:ℝ) ≤ (scale b:ℝ) := Nat.cast_le.mpr (by unfold scale; omega)
  exact mul_self_le_mul_self (by positivity) e

theorem small_fit (w : Thin b k r s A D) : ((count D + 1:ℕ):ℝ) ≤ (scale b:ℝ) ^ small b k := by
  unfold small
  split
  next h =>
    have h₁ : 1 ≤ k ^ 3 := one_le_pow₀ z.marks
    have h₂ : k^6 ≤ b := (Nat.pow_le_pow_right z.marks (by decide : 6 ≤ 8)).trans h
    have h₃ := w.dense h
    have e : (count D + 1)^2 ≤ scale b := calc
      _ ≤ (4001*k^3)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 16008001*k^6 := by ring
      _ ≤ _ := Nat.mul_le_mul (by decide : 16008001 ≤ 16777216) h₂
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt_of_sq_le (by exact_mod_cast e))
  next h =>
    rw [Real.rpow_one]
    have := z.pos
    have y : count D ≤ s := w.runs.bound
    have := z.steps
    exact_mod_cast (show count D+1 ≤ scale b by unfold scale; omega)

end Bounds


end NR15.Exception.Kernel
