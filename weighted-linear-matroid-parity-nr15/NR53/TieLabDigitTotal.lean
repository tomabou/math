import NR53.TieLabDigitBudgetScale

/-! Every cost in a trial fits the same per-digit allowance. -/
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

theorem fee_bound :
    fee t ed ≤ combined ed * allowance δ (exponent ed) t.source := by
  have a := auxiliary t ed
  have p := compression t ed
  have u := t.inflate ed.e.pos t.original_size.1 t.original_size.2
  have b := bound_phase t ed.e ed.z
  have h := allowance_larger (δ:=δ) le_rfl
    (show 2 ≤ power ed.e ed.z by unfold power;omega) t.source
  have m := u.trans (mul_le_mul_of_nonneg_left h
    (by unfold Phase.Trial.amplification;positivity))
  have r := p.trans (mul_le_mul_of_nonneg_left h (by positivity))
  unfold fee runPrice combined exponent
  linarith only [a,m,b,r]

end NR53.Branched.Rescan.Outer
