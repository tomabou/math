import NR53.TieLabDigitFormat

/-! Realize the terminal dual on the original paid input. -/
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

theorem exact_sheet :
    NR53.Sheet t.x.matrix (realMoney t ed) (t.x.decode (basis t ed))
      (result t ed).a (result t ed).d := by
  obtain ⟨n,a,u⟩ := marked_terminal t ed
  have ex : Extension t.x.matrix (physical t.x t.a) := Stamp.extension t.valid
  exact Tight.front_sheet (front_agree t ed) (mask_best t ed).best.1 ex u
    (ed.good t).sums

end NR53.Branched.Rescan.Outer
