import GMP.Adaptive.Growth
import GMP.Adaptive.Test

/-!
# The small branch is linear in the original input size

The coefficient depends only on L. The nonempty bound remains
valid at zero retained pairs and at the empty input.
-/

namespace GMP.Adaptive

open Compact

def factor (L : ℕ) := 640+14112*4^L

variable {n m : ℕ} (L : ℕ) (G : Instance (Fin n) (Fin m))

theorem bound (admit : allowed G L = true) :
    131+65*n+636*m+Shortcut.limit G.retained.card G.active.card G.retained.card +
      (4*(G.retained.card-L)+17) ≤ factor L*(n+m+1) := by
  have h := linear G L (of_decide_eq_true admit)
  rw [factor,add_mul]
  have := G.retained_le
  omega

theorem overhead_le :
    4*(G.retained.card-L)+17 ≤ factor L*(n+m+1) := by
  rw [factor,add_mul]
  have := G.retained_le
  omega

noncomputable def charge :=
  (factor L : ℝ)*Reduction.ArrayCode.factor 0

theorem nonnegative : 0 ≤ charge L :=
  mul_nonneg (Nat.cast_nonneg _) (le_trans (by norm_num) (Reduction.ArrayCode.factor_ge le_rfl))

theorem fit :
    ((factor L*(n+m+1) : ℕ) : ℝ) ≤ charge L * Simplified.rate G := by
  rw [charge,mul_assoc,Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (Nat.cast_le.mpr (show n+m+1 ≤ 131+65*n+636*m by omega)).trans (outside_le G)

end GMP.Adaptive
