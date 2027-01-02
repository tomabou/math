import NR53.TightRate
import NR53.HeightRate
import NR53.FirstInflate
import NR53.TierPotential

/-! The executed output has a linear number of auxiliary pairs. Its compression and all printed cells fit the input dimensions used for the digit budget. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Tight
open Matrix Finset Skew Phys Front Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ} {A : Mat F r p}
  {J K : Selection p} {w : Fin p → ℤ} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p (∅ : Selection r)) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {v : Addr} {x : Tableau F} {z : Depot F} {l : Ordinary.Answer}
  {d₀ : Packing.IndexStack F}
open Rounds
variable {k : ℕ} {δ : ℝ} {d : Reader F} {t : Trial F}
variable {I : Type*} {T : I → ℝ}

/-! All terminal work of an executed digit, including matrix compression and relabelling, fits the allowance without a term for the uncompressed number of nodes. -/

theorem directory_reserve (e : 0 < δ) (t : Trial F) : directoryTime t ≤ t.reserveAt δ := by
  have a : 1 ≤ (t.maxRow:ℝ) := by exact_mod_cast t.room.2.2.2.2.2.1
  have b : 1 ≤ (logFactor t.maxSpan:ℝ) := by exact_mod_cast logFactor_pos _
  have h : (t.maxRow:ℝ) ≤ (t.maxRow:ℝ)^(5/3+δ) :=
    Real.self_le_rpow_of_one_le a (by linarith)
  unfold directoryTime Trial.unitArea Trial.reserveAt Launch.envelope
  exact mul_le_mul (mul_le_mul_of_nonneg_right h (by positivity))
    (by nlinarith) (by positivity) (by positivity)

end NR53.Branched.Tight
