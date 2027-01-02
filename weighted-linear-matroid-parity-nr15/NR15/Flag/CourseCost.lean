import NR15.Flag.Course

/-! Uniform upper rates for every level including empty
ones. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Course
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Sight Echo Parcel
variable {δ : ℝ} {u : Bool}

variable {n i j k t b l : ℕ}

variable {J : Relay.Solver F}

variable (pos : 0 < δ) {m : ℕ}

include pos
theorem floor (N R : ℕ) : 1 ≤ fare δ N R :=
  (Parcel.budget _ _ _ pos).trans (le_max_left _ _)

theorem rates (h : k ≤ count N) : dueCost δ N R k ≤ fare δ N R := by
  have u : 0 ≤ Echo.cost δ (N,R,false) := zero_le_one.trans (floor_cost _ pos)
  have v : 0 ≤ Echo.cost δ (N,R,true) := zero_le_one.trans (floor_cost _ pos)
  refine le_trans ?_ (le_max_left _ _)
  unfold dueCost Parcel.tax Echo.price
  exact add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr h) le_rfl) u)
    (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr h) le_rfl) v))

theorem covers (N R m : ℕ) :
    1 ≤ price δ N R m ∧ (m:ℝ) ≤ price δ N R m ∧
    (logFactor N:ℝ) ≤ price δ N R m ∧ (count N:ℝ)*fare δ N R ≤ price δ N R m := by
  have h : (count N:ℝ)*fare δ N R ≤ price δ N R m := le_add_of_nonneg_left (by positivity)
  have b : (m:ℝ)+1 ≤ price δ N R m := le_add_of_nonneg_right
    (mul_nonneg (by positivity) (zero_le_one.trans (floor pos _ _)))
  exact ⟨(le_add_of_nonneg_left (by positivity)).trans b,
    (le_add_of_nonneg_right zero_le_one).trans b,
    (Nat.cast_le.mpr (Nat.le_succ _)).trans
      ((le_mul_of_one_le_right (by positivity) (floor pos _ _)).trans h),h⟩

end NR15.Flag.Ordered.Bottom.Pass.Course
