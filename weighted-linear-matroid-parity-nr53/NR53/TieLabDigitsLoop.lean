import NR53.TieLabDigitsAdvance

/-! Bound the full digit loop by count times the uniform per-digit budget. -/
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
open SweepDigits (laneCap)
variable {ε : ℝ}

theorem paid_active (p : δ ≤ ε) :
    Paced F Subtype.val (answer ed) (Phase.total ε (exponent ed))
      (fun i => laneCap i.val) := by
  have h := ed.e.pos.trans_le p
  have c := Phase.total_budget F h (exponent ed)
  have src := Paid.input (F:=F) (a:=Phase.bundle (F:=F)) (T:=Phase.total ε (exponent ed))
  have loop : Paced F Phase.bundle (fun i => current ed i (count i))
      (Phase.total ε (exponent ed)) (fun i => laneCap i.val) := by
    refine Paced.amortized (s:=current ed) (U:=fun i _ => Phase.allowance ε (exponent ed) i)
      (n:=Phase.count) c (fun i _ _ => Phase.budget F h _ i) 1 ?_
      (src.fst.snd.paced _) ((paid_initial ed h).paced _) (paid_advance ed p)
    intro i
    simp [Phase.total]
  exact (Phase.paid_bundle h).into loop.fst

end NR53.Branched.Rescan.Outer
