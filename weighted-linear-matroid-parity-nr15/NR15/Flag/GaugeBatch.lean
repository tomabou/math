import NR15.Flag.GaugePiece

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Raise
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Ordinary Phase Repair.Actual Repair.Actual.Forest
open Substitute.Pool Refill Phys.Uncut Phys.Uncut.Timeline.Track
open Phys.Reader.Collect.ByOwner NR15.Chart NR15.Flag.PairGauge
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p r h : ℕ}
  {ι : Type*} {T : ι → ℝ} {S : Selection r} {book : Layout p S n}
  {L : Prices r h} {c : Fin p → ℤ} {J V : Selection p}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ} {A : Mat F r p} {l : Answer}
  {solver : Sparse.Input F → Sparse.Stage F} {B : Batch F} {D : NR15.Chart.Marks F}

def Batch.revise (B : Batch F) (solver : Sparse.Input F → Sparse.Stage F)
    (l : Mem Bool) (D : NR15.Chart.Marks F) :=
  updated B.pairs B.input.1 l (Review.output solver B.run).2.2 D

theorem Valid.recorded [NeZero n] (t : Valid B book α q A c L J V l)
    (issuer : Issuer F) (g : Solves solver) (h : Recorded A J book B.start D) :
    Recorded A J book (B.done solver).1 (B.revise solver l.1 D) := by
  have u := t.prepared
  have m := u.maps (solver:=solver)
  unfold Batch.revise
  rw [t.count]
  exact Partitioned.recorded (X₀:=B.start) (κ:=B.tape)
    (fees:=(Review.output solver B.run).2.1) (u.partitioned issuer g) issuer g
    m.1 m.2.1 m.2.2 t.archive t.holds t.twin t.raised
    (fun i w => ⟨t.same i w,u.free issuer g i w⟩) h

end NR53.Branched.Rescan.Renew.Raise

