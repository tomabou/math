import NR15.Flag.LoomBatch

/-! Entrywise update and relinking cost on the target array. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Loom
open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F]
  {X Y : Type} {ι : Type*} {δ : ℝ}
  {u v m n d i j k b w l t a c h : ℕ}
  {T V : ι → ℝ}

open Dyad
variable {x : Board F} {y : Group F}

theorem area (e : 0 < δ) (x : Board F) :
    ((rows x:ℝ)+1)*((cols x:ℝ)+1) ≤ amount δ x := by
  unfold amount
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · gcongr
    exact le_add_of_nonneg_right (by positivity)
  unfold unit
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (factor_one e _))
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (by norm_num))
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) (steps x)]

theorem box (e : 0 < δ) (x : Board F) :
    (rows x:ℝ) ≤ amount δ x ∧ (cols x:ℝ) ≤ amount δ x ∧
    (rows x:ℝ)*cols x ≤ amount δ x := by
  have q := area e x
  have a := Nat.cast_nonneg (α:=ℝ) (rows x)
  have b := Nat.cast_nonneg (α:=ℝ) (cols x)
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

end NR15.Flag.Loom
