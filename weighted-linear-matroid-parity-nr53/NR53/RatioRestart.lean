import NR53.ArchiveFee
import NR53.RatioPrice
import NR53.RatioTariff

/-! Keep the cost of the cheaper of the two executed matrix routines through the restart bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds
open Phys.Reader Postorder.Split
variable {δ : ℝ} {r n m p N j u H : ℕ}

def trimmedPage (δ : ℝ) (r N : ℕ) :=
  WideChoice.tariff (9/4+δ) r N * (logFactor N:ℝ)^2

theorem trimmed_plain (δ : ℝ) (r N : ℕ) : trimmedPage δ r N ≤ pageRate δ r N := by
  unfold trimmedPage pageRate
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [wideTime,show 9/4+δ-1 = 5/4+δ by ring] using WideChoice.use_plain (9/4+δ) r N

theorem trimmed_matrix (e : 0 < δ) (a : m ≤ r) (l : n ≤ N) (c : j ≤ N) :
    WideChoice.tariff (9/4+δ) m n * ((logFactor j:ℝ)+1) ≤ 2*trimmedPage δ r N := by
  have z : (logFactor j:ℝ) ≤ logFactor N := by exact_mod_cast logFactor_mono c
  have w : 1 ≤ (logFactor N:ℝ) := by exact_mod_cast logFactor_pos _
  have q : (logFactor j:ℝ)+1 ≤ 2*(logFactor N:ℝ)^2 := by nlinarith
  unfold trimmedPage
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul (WideChoice.increase (by linarith) a l) q (by positivity) (WideChoice.nonneg ..)

end NR53.Branched.Rounds
