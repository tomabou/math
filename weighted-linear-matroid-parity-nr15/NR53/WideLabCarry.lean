import NR53.WideLabWindow
import NR53.WideLabRefill
import NR53.LaneReload
import NR53.SweepCommon
import NR53.SparsePressInvoice
import NR53.FleetSide
import NR53.OrientNew
import NR53.TerminalCompact
import NR53.HeightRate

/-! A seed is retained across an inactive tick, and is replaced by the second refill at an active tick. The initial empty directory needs no stored frames. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds.Sweep.Wide
open Front Phys.Uncut
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}
variable {s : State F}
variable {j : ℕ} {u : ℕ} {v : Grid F}
  {A : I → Launch.Task F} {S : I → State F} {B : I → ℕ} {V : I → Grid F}
  {C : ∀ i, Fin (A i).1.pairs → ℤ}
variable {b : ℕ} {Z : I → State F × Phys.Uncut.RankedGrid F} {z : State F × Phys.Uncut.RankedGrid F} {T : I → ℝ}
variable {Q : I → ℕ}
variable {t : Trial F} {D : I → Archive.Wide.Seed F} {s₀ : Archive.Wide.Seed F}
  {J : Issuer F} {b₅ : ℕ}

theorem area_cap {width height span blocks size m : ℕ} (n : width ≤ span)
    (c : blocks ≤ 6*height+2) (r : height ≤ 2*m) (a : size ≤ 10*span)
    (p : 0 < m) :
    width*(blocks+1)+size ≤ 10000*span*m := by
  have y := Nat.mul_le_mul n (show blocks+1 ≤ 15*m by omega)
  rw [show span*(15*m) = 15*(span*m) by ring] at y
  have t := Nat.le_mul_of_pos_right span p
  rw [Nat.mul_assoc]
  omega

end NR53.Branched.Rounds.Sweep.Wide
