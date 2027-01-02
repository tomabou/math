import NR15.Flag.ParcelSlot

/-! One pass constructs the slot schedule, its offsets, and
both reverse maps. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Parcel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Sight Echo
variable {δ : ℝ} {u : Bool}

variable {n i j k t b l : ℕ}

def unit (N : ℕ) := Merge.price N + 3*(N:ℝ)
def cost (N R : ℕ) := ((quota R:ℝ)+1)*unit N
def Bounded (x : Root F) (R : ℕ) :=
  size x.1 ≤ quota R ∧ ∀ j < size x.1, (Fold.fringe (lists x.1 j)).1 ≤ x.2 ∧
    (Fold.light (lists x.1 j)).1 ≤ x.2 ∧ extra x.1 j ≤ 3*x.2

theorem one (N : ℕ) : 1 ≤ unit N :=
  (Merge.floor _).trans (le_add_of_nonneg_right (by positivity))

theorem bound (N : ℕ) : (N:ℝ) ≤ unit N :=
  (Merge.base _).trans (le_add_of_nonneg_right (by positivity))

theorem floor (N R : ℕ) : 1 ≤ cost N R :=
  one_le_mul_of_one_le_of_one_le (by simp) (one _)

theorem sort_le (b : n ≤ N) : Merge.price n ≤ unit N := by
  refine le_trans ?_ (le_add_of_nonneg_right (show (0:ℝ) ≤ 3*N by positivity))
  unfold Merge.price
  exact mul_le_mul (Nat.cast_le.mpr (Nat.add_le_add_right b _))
    (add_le_add (Nat.cast_le.mpr (logFactor_mono b)) le_rfl) (by positivity) (by positivity)

theorem extra_le (b : n ≤ 3*N) : (n:ℝ) ≤ unit N := by
  have v : 0 ≤ Merge.price N := zero_le_one.trans (Merge.floor _)
  exact le_trans (show (n:ℝ) ≤ 3*N by exact_mod_cast b) (le_add_of_nonneg_left v)

end NR15.Flag.Ordered.Bottom.Pass.Parcel
