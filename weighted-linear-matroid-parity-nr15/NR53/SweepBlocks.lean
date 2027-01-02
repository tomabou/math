import NR53.SweepRun
import NR53.RoundsBounds
import NR53.WindowStopBoth
import NR53.RetryCount
import NR53.HeightFactor
import NR53.StreakCycle
import NR53.QuotaSource
import NR53.EnumLabels

/-! Compute the initial numerical table and projected dictionary from the ordinary initial arrays. The holding width is computed from the task dimensions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds.Sweep
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}
variable {s : State F}
variable {j : ℕ} {u : ℕ} {v : Grid F}
  {A : I → Launch.Task F} {S : I → State F} {B : I → ℕ} {V : I → Grid F}
  {C : ∀ i, Fin (A i).1.pairs → ℤ}
variable {b : ℕ} {Z : I → State F × Phys.Uncut.RankedGrid F} {z : State F × Phys.Uncut.RankedGrid F} {T : I → ℝ}

def widthAt (x : Launch.Task F) := Interval.scale (cap x) ^ 4

theorem width_pos (x : Launch.Task F) : 0 < widthAt x :=
  Nat.pow_pos (Interval.scale_pos _)

/-! The size of a pending block is chosen from the live mask. Both the population count and the scalar comparison are executed. -/
def block (b : ℕ) (x : Launch.Task F) (s : State F) : ℕ :=
  if b < liveCount x s then 1 else b

theorem block_bounds (p : 0 < b) : 0 < block b x s ∧ block b x s ≤ b := by
  unfold block
  split <;> omega

end NR53.Branched.Rounds.Sweep
