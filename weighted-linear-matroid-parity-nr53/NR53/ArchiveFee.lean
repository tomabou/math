import NR53.ResetProgram
import NR53.Charge

/-! Dimension-only bound for all the terms in rebuilding the dictionary.
The same estimate can be used with the true size, or a larger padded size. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Branched.Rounds
open Phys.Reader
variable {δ : ℝ} {r n m p N u a b j : ℕ}

def pageRate (δ : ℝ) (r N : ℕ) :=
  (r:ℝ)^(5/4+δ)*N*(logFactor N:ℝ)^2

theorem page_input (e : 0 < δ) (a : 1 ≤ r) (N : ℕ) : (r:ℝ)*N ≤ pageRate δ r N := by
  have l : 1 ≤ (logFactor N:ℝ) := by exact_mod_cast logFactor_pos _
  have h : 1 ≤ (r:ℝ) := by exact_mod_cast a
  exact (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le h (by linarith :
    1 ≤ 5/(4:ℝ)+δ)) (Nat.cast_nonneg N)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l))

end NR53.Branched.Rounds
