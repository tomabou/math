import NR53.TieLabLaneStock
import NR53.WideLabWindow
import NR53.Charge

/-! Expose the archive seed and the block session for a special instruction. -/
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
variable (y : Trip F) (v : I → Trip F) (e : Guard.Kit F δ)

section

def Trip.supply := Window.Wide.feed y.job y.grid y.K y.W y.block y.seed
def Trip.drive := Window.Wide.drivePrice δ e.E y.job y.K y.large
def Trip.peak := y.cap δ + y.drive e + y.fastBill e

theorem Trip.drive_nonnegative : 0 ≤ y.drive e :=
  ((Branched.readyWork (fun _ : Unit => y.job)).budget.nonneg ()).trans
    (Window.Wide.work_le_price ..)

theorem Trip.peak_initial : y.cap δ ≤ y.peak e :=
  (le_add_of_nonneg_right (y.drive_nonnegative e)).trans
    (le_add_of_nonneg_right (zero_le_one.trans Guard.one))

theorem Trip.peak_drive : y.drive e ≤ y.peak e :=
  (le_add_of_nonneg_left (zero_le_one.trans Guard.one)).trans
    (le_add_of_nonneg_right (zero_le_one.trans Guard.one))

theorem Trip.peak_bill : y.fastBill e ≤ y.peak e :=
  le_add_of_nonneg_left (add_nonneg (zero_le_one.trans Guard.one) (y.drive_nonnegative e))

include e
theorem pay_supply :
    Paced F (fun i => (v i).incoming) (fun i => (v i).supply)
      (fun i => (v i).cap δ) (fun i => (v i).pause) := by
  have a := pay_direct v e.pos
  exact (a.thenPaid (Window.fixed_sizes (fun i => (v i).job) (fun i => (v i).grid)
    (fun i => (v i).block) (trip_budget v))).pair ((pay_seed v e.pos).paced _)

end

/-! Implement the simultaneous special movement with the event service. -/
theorem Trip.lag_bound : logFactor y.large ≤ 5*y.pause :=
  logFactor_scale (k:=4) le_rfl

theorem pay_rapid_move :
    Paced F (fun i => (v i).incoming) (fun i => (v i).arrival)
      (fun i => (v i).peak e) (fun i => (v i).pause) := by
  obtain ⟨W,_,q⟩ := Window.Wide.drive_send (X:=fun i => (v i).job)
    (V:=fun i => (v i).grid) (K₁:=fun i => (v i).K) (N₁:=fun i => (v i).W)
    (s₁:=fun i => (v i).block) (B:=fun i => (v i).large) (D:=fun i => (v i).seed)
    e.service (fun i => (v i).equipped) (fun i => (v i).eligible)
    (fun i => ⟨(v i).stock e.pos,(v i).row_short⟩) (fun i => (v i).wide_cap)
    (fun i => (v i).withSeed e.pos) e.pos
  have t := constant_delay q 5 (V:=fun i => (v i).pause) (fun i => (v i).lag_bound)
  have z := ((pay_supply v e).mono (fun i => (v i).peak_initial e)).seq
    (t.mono (fun i => (v i).peak_drive e))
  have w := (pay_summary v e.pos).mono (fun i => (v i).peak_initial e)
  exact z.fst.pair (w.pair z.snd.fst)

/-! Bring the special movement back to the common display format. -/
theorem pay_special :
    Paced F (fun i => (v i).incoming) (fun i => display ((v i).fastBoard e))
      (fun i => (v i).peak e) (fun i => (v i).pause) := by
  have a := pay_rapid_move v e
  have w := a.snd.seq ((pay_entry v e.pos).mono (fun i => (v i).peak_initial e))
  have k := w.seq ((fast_run e v).mono (fun i => (v i).peak_bill e))
  have n := w.snd.fst.fst
  have b := n.fst.fst.pair (a.fst.pair (n.snd.snd.fst.pair k))
  exact b.thenPaid ((pay_close v e.pos (fun i => (v i).fastState e)
    (fun i => (v i).b.1.1)).mono (fun i => (v i).peak_initial e))

end NR53.Branched.Rescan.Outer
