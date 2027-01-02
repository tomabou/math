import NR15.Flag.Echo

/-! Simple arithmetic for one external replay. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Echo
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R n i j k l s t v w a b c : ℕ}
    {z : Ids}



open Sight
variable {δ : ℝ} {u : Bool}

variable {p : Params} {b : ℝ} {m : ℕ}

theorem floor (p : Params) : 1 ≤ area p :=
  one_le_mul_of_one_le_of_one_le (by simp) (le_add_of_nonneg_left (by positivity))

theorem area_covers (h : area p ≤ b) :
    (D p:ℝ) ≤ b ∧ (W p:ℝ) ≤ b ∧ (D p:ℝ)*(W p:ℝ) ≤ b := by
  unfold area at h
  have u : (0:ℝ) ≤ (D p:ℝ)*(W p:ℝ) := by positivity
  have v : (0:ℝ) ≤ (D p:ℝ)*(quota p.2.1:ℝ) := by positivity
  constructor
  · linarith [Nat.cast_nonneg (α:=ℝ) (W p),Nat.cast_nonneg (α:=ℝ) (quota p.2.1)]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (D p),Nat.cast_nonneg (α:=ℝ) (W p),
    Nat.cast_nonneg (α:=ℝ) (quota p.2.1)]

theorem charge (w : m ≤ W p + quota p.2.1 + 1) : (D p:ℝ)*m ≤ area p := by
  have v : (m:ℝ) ≤ (W p:ℝ)+quota p.2.1+1 := by exact_mod_cast w
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) v (by positivity) (by positivity)

variable (pos : 0 < δ)
include pos

theorem cover (p : Params) :
    ((p.1:ℝ)+1)*((quota p.2.1:ℝ)+1) ≤ cost δ p ∧ area p ≤ cost δ p ∧
    Patch.fee δ (allowance p.1 p.2.1 p.2.2) (quota p.2.1) (D p) (quota p.2.1) ≤
      cost δ p := by
  have u : 0 ≤ Patch.fee δ (allowance p.1 p.2.1 p.2.2) (quota p.2.1) (D p) (quota p.2.1) :=
    (show (0:ℝ) ≤ (D p:ℝ)+quota p.2.1+1 by positivity).trans (Script.billed pos)
  have w := zero_le_one.trans (floor p)
  unfold cost
  exact ⟨(le_add_of_nonneg_right w).trans (le_add_of_nonneg_right u),
    (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right u),
    le_add_of_nonneg_left (by positivity)⟩

theorem size_le (h : m ≤ quota p.2.1) : (m:ℝ) ≤ cost δ p := by
  exact (Nat.cast_le.mpr h).trans ((le_add_of_nonneg_right zero_le_one).trans
    ((le_mul_of_one_le_left (by positivity) (by simp)).trans (cover pos p).1))

end NR15.Flag.Ordered.Bottom.Pass.Echo
