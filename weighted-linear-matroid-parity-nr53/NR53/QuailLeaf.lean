import NR53.RecoveryBound
import NR53.GrebePowers
import NR53.QuailProgram

/-! Every small subtree uses its own row count, including a width possibly much larger than that count. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Upper
open Finset Substitute Substitute.Pool Branch NR53.Recovery.Labels
variable {m D m' D' n N : ℕ} {s B : ℝ}
open Pins
variable {F : Type} [Field F] [DecidableEq F] {J K : Type*}
variable {h u r w ℓ k : ℕ} {δ : ℝ}

def limitRate (δ : ℝ) (h N : ℕ) :=
  (h:ℝ)^(1/4+δ)*(logFactor N:ℝ)^2

theorem limitRate_nn (δ : ℝ) (h N : ℕ) : 0 ≤ limitRate δ h N := by
  unfold limitRate
  positivity

theorem leaf_rate (e : 0 < δ) (a : m ≤ h) (b : m ≤ N) (c : n ≤ N) :
    target δ m n ≤ (m:ℝ)*N*limitRate δ h N := by
  apply ((target_width δ m c).trans (target_plain δ m N)).trans
  have r := from_total (show (1:ℝ) ≤ 5/4+δ by linarith) a
  rw [show (5:ℝ)/4+δ-1=1/4+δ by ring] at r
  have q := Nat.cast_le (α:=ℝ) |>.mpr (logFactor_mono b)
  apply le_trans (b:=((m:ℝ)*(h:ℝ)^(1/4+δ))*N*logFactor N*logFactor N)
  · gcongr
  unfold limitRate
  exact le_of_eq (by ring)

end NR53.Recovery.Upper
