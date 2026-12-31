import NR53.TieLabDigitAnswer

/-! Project optimality to the ordinary marked task. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

variable (t : Phase.Trial F) (ed : Edition F δ)

theorem mask_best :
    OptimalMask t.x (basis t ed) (markMap t ed) := by
  have k : Extension t.x.matrix (physical t.x t.a) := Stamp.extension t.valid
  obtain ⟨a,b⟩ := (at_finish t ed).final_minimum
  have g := front_best (J:=chosen (t.x.pairs+extra t.a) (basis t ed)) k
    (W:=money t ed) (w:=realMoney t ed) (front_agree t ed) a b
  rw [front_chosen] at g
  exact ⟨t.pos,g⟩

end NR53.Branched.Rescan.Outer
