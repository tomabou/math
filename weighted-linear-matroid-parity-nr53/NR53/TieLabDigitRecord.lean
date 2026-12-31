import NR53.TieLabDigitExact

/-! Preserve the primal and dual records of the next digit. -/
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

theorem recorded :
    Phase.Invariant t.x (next t ed) ∧ Recorded t.x (next t ed) := by
  have o := (result t ed).pack_spec (L:=t.x.matrix)
    (w:=realMoney t ed) (J:=t.x.decode (basis t ed)) t.pos (exact_sheet t ed)
  exact ⟨o.2.1,o.1,o.2.2.2.1⟩

theorem prepared : (result t ed).Prepared :=
  ⟨t.pos,t.x.matrix,realMoney t ed,t.x.decode (basis t ed),exact_sheet t ed⟩

end NR53.Branched.Rescan.Outer
