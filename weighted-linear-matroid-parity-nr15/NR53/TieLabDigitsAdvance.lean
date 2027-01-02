import NR53.TieLabDigitsOne

/-! Set up the unmarked seed at the first frame. -/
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

theorem paid_initial (h : 0 < ε) :
    Paid F Phase.bundle (fun i => current ed i 0) (Phase.total ε (exponent ed)) := by
  have c := Phase.total_budget F h (exponent ed)
  have src := Paid.input (F:=F) (a:=Phase.bundle (F:=F)) (T:=Phase.total ε (exponent ed))
  have zero := (src.pair ((Fixed.num 0).paid Phase.bundle c)).thenFixed Phase.fixed_view c
  have first := zero.seq ((Phase.paid_seed h (d:=exponent ed)).mono
    (fun i => Phase.part i h (exponent ed)))
  exact first.congr (fun i => (first_digit ed i).symm)

/-! Decode the actual next frame at each digit index. -/
theorem paid_advance (p : δ ≤ ε) :
    Paced F (fun j : Phase.Pass F => ((Phase.bundle j.1,j.2.val),current ed j.1 j.2.val))
      (fun j => current ed j.1 (j.2.val+1)) (fun j => Phase.allowance ε (exponent ed) j.1)
      (fun j => laneCap j.1.val) := by
  have u := Paid.input (F:=F)
    (a:=fun j : Phase.Pass F => ((Phase.bundle j.1,j.2.val),current ed j.1 j.2.val))
    (T:=fun j => Phase.allowance ε (exponent ed) j.1)
  have q : Budget (fun j : Phase.Pass F => Phase.allowance ε (exponent ed) j.1) :=
    fun j => Phase.budget F (ed.e.pos.trans_le p) _ j.1
  have j := u.fst.snd.thenFixed (Fixed.var.inc (Fixed.num 1)) q
  have row := (u.fst.fst.pair j).thenFixed Phase.fixed_view q
  exact (row.pair u.snd).into (paid_digit ed p)

end NR53.Branched.Rescan.Outer
