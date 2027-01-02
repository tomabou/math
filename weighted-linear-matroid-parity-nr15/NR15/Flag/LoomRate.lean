import NR15.Flag.LoomSelect

/-! A fixed target level charges each axis once, each constant
interval twice. Both terms multiply the same per-unit rate. -/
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

def unit (δ : ℝ) (x : Board F) := (9:ℝ) * ((cols x + steps x + 1:ℕ):ℝ) * factor δ (steps x)

theorem unit_one (e : 0 < δ) (x : Board F) : 1 ≤ unit δ x :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by simp; positivity)) (factor_one e _)

theorem per_group (e : 0 < δ) (z : 0 < width y) :
    cost δ y ≤ ((width y:ℝ) + inner y)*unit δ y.1 := by
  have s := short y
  let U := (width y : ℝ)+inner y
  let V := ((cols y.1 + steps y.1 + 1:ℕ):ℝ)
  let q := factor δ (steps y.1)
  have t : scanCost y ≤ V*(3*U) := by
    unfold scanCost
    apply mul_le_mul _ _ (by positivity) (by unfold V; positivity)
    · unfold V
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) (cols y.1)]
    unfold U
    linarith [Nat.cast_nonneg (α:=ℝ) (inner y),(Nat.one_le_cast (α:=ℝ)).mpr z]
  have a : (((width y+(inner y+1))*(cols y.1+(inner y+1)):ℕ):ℝ) ≤ 2*U*V := by
    rw [Nat.cast_mul]
    apply mul_le_mul _ (Nat.cast_le.mpr (show cols y.1+(inner y+1) ≤ cols y.1 + steps y.1 + 1 by omega))
      (by positivity) (by unfold U; positivity)
    unfold U
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (inner y),(Nat.one_le_cast (α:=ℝ)).mpr z]
  have h : bill δ (width y) (cols y.1) (inner y) ≤ 3*(2*U*V)*q :=
    mul_le_mul (mul_le_mul_of_nonneg_left a (by norm_num))
      (factor_mono e s) (by unfold factor; positivity) (by unfold U V; positivity)
  have f : 1 ≤ q := factor_one e _
  have h₀ := t.trans (le_mul_of_one_le_right (by unfold V U; positivity) f)
  exact (add_le_add h₀ h).trans_eq (show V*(3*U)*q+3*(2*U*V)*q = U*(9*V*q) by ring)

end NR15.Flag.Loom
