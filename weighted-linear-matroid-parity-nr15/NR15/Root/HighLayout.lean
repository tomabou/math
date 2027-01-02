import NR15.Root.HighOrigin
import NR15.Root.HighReserve
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Dawn
open NR15.Digit
open NR15.Digit.Prime (fee covers budget count_le dense)
open NR53 NR53.Phys NR53.Skew NR53.Front NR53.Wedge NR53.Branched
open NR53.Phase NR53.Ordinary NR53.Packing Finset Matrix
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p n h : ℕ}
  {J : Selection p} {S : Selection r} {A B : Mat F r p}
  {L : Prices r h} {c : Fin p → ℤ}

variable {σ : ℝ} (s : 5/4 < σ)
include s

theorem pay_axial :
    Paid F (data (F:=F)) axial (fee σ) :=
  Range.paid_axial _ (budget (by linarith)) fun t => (covers (by linarith : 1 ≤ σ) t).1

theorem pay_labels :
    Paid F (data (F:=F)) (label) (fee σ) := by
  have a : 1 ≤ σ := by linarith
  have b := budget (F:=F) a
  have p := (Range.paid_ends (F:=F) (data (F:=F)) b (fun t => (covers a t).1)).fst
  have e : Fixed F (fun v : (Legs.Data F × Mem ℕ) × ℕ => Prime.pair v.1.1 v.1.2 v.2) := by circuit
  exact (Paid.input.fst.pair p).seq (Fixed.payTab Fixed.var.fst.fst.fst.snd
    (show Fixed F (fun _ : Legs.Data F × Mem ℕ => ((0,0,0,0):Chart.Cell F)) by circuit)
    e (fun t => ((data t).1,Range.left (data t))) b (fun t => (count_le a t).2))

theorem pay_origin :
    Paid F (data (F:=F)) origin (fee σ) := by
  have b := budget (F:=F) (show 1 ≤ σ by linarith)
  have x := (Paid.input (F:=F) (a:=data (F:=F)) (T:=fee σ)).fst
  have z := ((Fixed.bit (F:=F) false).empty.pair (Fixed.bit true).empty).paid (data (F:=F)) b
  exact (x.fst.fst.pair ((pay_axial s).fst.pair x.fst.snd.snd)).pair z

def dict (t : Stage F) := post (origin t) (axial t).2.1 (axial t).2.2

set_option maxHeartbeats 800000 in
theorem pay_surface :
    Paid F (data (F:=F)) surface (fee σ) := by
  have a : 1 ≤ σ := by linarith
  have v (t : Stage F) : Valid (origin t) := units_valid _
  have q : Paid F (data (F:=F)) dict (fee σ) :=
    ((pay_origin s).pair (pay_axial s).snd).seq
      ((paid_post (s:=origin (F:=F)) (u:=fun t => (axial t).2.1) (v:=fun t => (axial t).2.2)
        (dense s) v).mono (fun t => (covers a t).2.1))
  have p := (pay_origin s).seq (paid_pairTips origin v (budget a)
      (fun t => (count_le a t).1) (fun t => (count_le a t).2))
  exact (q.pair p).seq (paid_load _ (budget a) (fun t =>
    (Nat.cast_le.mpr (size t).2).trans (covers a t).2.2))

theorem pay_panel :
    Paid F (fun t : Stage F => (t.task,data t)) (fun t => Tier.Study.panel (frame t)) (fee σ) := by
  have b := budget (F:=F) (show 1 ≤ σ by linarith)
  have r := Paid.input (F:=F) (a:=fun t : Stage F => (t.task,data t)) (T:=fee σ)
  have z := r.snd
  exact ((z.seq (pay_origin s)).snd.pair (r.fst.snd.snd.pair (z.seq (pay_surface s)))).pair
    (((Fixed.bit false).empty.paid _ b).pair (z.seq (pay_labels s)))

end NR15.Root.High.Dawn
