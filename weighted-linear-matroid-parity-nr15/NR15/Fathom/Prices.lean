import NR15.Fathom.Amount
import NR15.Fathom.Spans
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Fathom

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest Matrix Finset
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR53.Branched NR53.Branched.Refill NR15.Spur NR15.Hull
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b l t k : ℕ} {κ : Replace.Packet F} {m : Mem Bool}
  {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool}
  {p : ι → Mem ℕ} {a : ι → Postorder.Split.Table}
  {n₀ d₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {e : ι → Bool}
  {scale : ι → Mouth.Scale} {key : ι → Mem ℕ}


open NR53.Repair.Actual.Observed
namespace Pays
variable (v : Pays n N H κ D)
include v

theorem range_cost :
    Runs.Short.tapeTime (Observed.layout n κ) D ≤ allowance N H := by
  have y : ((n:ℝ)+1) * logFactor κ.1 ≤ coin N := by
    rw [coin,mul_comm]
    exact mul_le_mul (Nat.cast_le.mpr (logFactor_mono v.len))
      (add_le_add_left (Nat.cast_le.mpr v.width) _) (by positivity) (by positivity)
  change (D.1+1:ℝ) * (((n:ℝ)+1) * logFactor κ.1) +
    (D.1+1:ℝ) * ((n:ℝ) + κ.1 + 1) ≤ _
  rw [← mul_add]
  apply le_trans _ v.expense
  exact mul_le_mul_of_nonneg_left (by linarith only [y,v.stock]) (by positivity)

theorem access :
    ((n:ℝ) + κ.1 + 1) * (D.1 + 1:ℝ) ≤ allowance N H := by
  rw [mul_comm]
  apply le_trans _ v.expense
  exact mul_le_mul_of_nonneg_left (by linarith only [v.stock,coin_pos N]) (by positivity)

theorem cache_cost (d : ℕ) (p : Mem ℕ) :
    Fast.timing (file n d κ,Observed.ranges n κ D p) ≤ allowance N H := by
  change (κ.1:ℝ) + (D.1 + 1:ℝ) * (n + 1:ℝ) ≤ _
  apply le_trans _ v.access
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) κ.1) (Nat.cast_nonneg (α:=ℝ) D.1)]

theorem width_fee : (n : ℝ) ≤ allowance N H :=
  ((base_nat v.width).trans (base_le _)).trans
    (le_trans (by linarith only [coin_pos N]) (enough ..))

theorem grid_fee (b : l ≤ n) :
    (D.1:ℝ) * (l+1:ℝ) ≤ allowance N H := by
  apply le_trans _ v.outer
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_trans (add_le_add_left (Nat.cast_le.mpr (b.trans v.width)) _) (base_le _)
end Pays


end NR15.Fathom
