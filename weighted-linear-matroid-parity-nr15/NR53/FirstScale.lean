import NR53.RampStart

/-! A common majorant for ordinary search, grouped recovery, and the physical input table. Only absolute changes of the two dimensions are used. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Launch
open Finset Phase Snapshot Ordinary
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
open NR53.Interval Packing
variable {m N r n L d t a b k : ℕ} {δ : ℝ}

def envelope (δ : ℝ) (m N : ℕ) : ℝ :=
  (m:ℝ)^(5/3+δ)*N*(logFactor N:ℝ)^2

theorem envelope_mono (e : 0 < δ) (p : r ≤ m) (q : n ≤ N) :
    envelope δ r n ≤ envelope δ m N := by
  have h := logFactor_mono q
  unfold envelope
  gcongr

theorem covers (e : 0 < δ) (p : 0 < m) :
    (m:ℝ)*N ≤ envelope δ m N := by
  have l : 1 ≤ (logFactor N:ℝ) := by exact_mod_cast logFactor_pos _
  have a : 1 ≤ (m:ℝ) := by exact_mod_cast p
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l))
  gcongr
  exact Real.self_le_rpow_of_one_le a (by linarith)

/-! The area estimate converts to the desired two-thirds time factor whenever the residual set is at least the cube root. The logarithm uses the actual cap. -/
theorem log_square (h : d + 2 ≤ (N+2)^2) :
    logFactor d ≤ 4*logFactor N := by
  have p : N+2 < 2^(logFactor N+1) := Nat.lt_pow_succ_log_self (by decide) _
  have l := Nat.pow_lt_pow_left p (by decide : (2:ℕ) ≠ 0)
  rw [← pow_mul] at l
  have z : logFactor d < (logFactor N+1)*2 :=
    Nat.log_lt_of_lt_pow (by omega) (h.trans_lt l)
  have := logFactor_pos N
  omega

end NR53.Launch
