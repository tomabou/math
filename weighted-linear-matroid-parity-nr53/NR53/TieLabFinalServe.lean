import NR53.LapwingReturnKit
import NR53.InitLabPeriodKinQuietJob

/-! A certified ticket pays for a final repair exactly when the period observed a change. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.MiddleRun.Quiet
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval Period Period.Bound
open Wedge Wedge.Spin Spin.Deferred
open scoped Classical symmDiff
open Renew Ledger.Restore
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {δ : ℝ} {E k : ℕ} {a : Visit F} {e : Stock.Engine F k δ}
  {D : Selection a.1.x.1.pairs} {l : Ordinary.Answer} {B : Ledger.Restore.Input F}

section
variable (j : Job a e)

def Job.price (E : ℕ) := j.B + due δ a +
  Stock.surcharge (j.y.ticket e)*repairFee E a.1.u a.1.N

theorem Job.more : j.B + due δ a ≤ j.price E :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (repair_pos ..))

theorem Job.funded : due δ a ≤ j.price E :=
  (le_add_of_nonneg_left (zero_le_one.trans j.trip.funds)).trans j.more

theorem Job.observed (h : (j.y.ticket e).2.1 = true) :
    repairFee E a.1.u a.1.N ≤ j.price E := by
  unfold price
  rw [Stock.surcharge,ite_eq_left h,Nat.cast_one,one_mul]
  exact le_add_of_nonneg_left (add_nonneg (zero_le_one.trans j.trip.funds) (fee_pos ..))

end

/-! Data supplied by the physical restoration of a quiet period. -/
structure Return (j : Job a e) (D : Selection a.1.x.1.pairs)
    (l : Ordinary.Answer) (B : Ledger.Restore.Input F) : Prop where
  valid : Feasible a.1.x.1.matrix (markedCost a.1.c (Rescan.marked a.2.val.setting))
    j.y.price D (j.y.after e)
  visible : D ∩ j.o.visible = j.J ∩ j.o.visible
  granted : Granted a.1.x.1.matrix (markedCost a.1.c (Rescan.marked a.2.val.setting))
    j.y.price D j.o.visible (j.y.after e) l B (4*a.1.u^4+2) (8*a.1.u^2)
  span : 13*(B.2.2.1.width+1) ≤ a.1.N
  size : B.2.2.1.count ≤ 200*a.1.N

/-! The physical count bound implies the logarithmic record bound. -/
section
variable {j : Job a e}

theorem Return.log (h : Return j D l B) :
    B.2.2.1.count ≤ 152*a.1.N*logFactor a.1.N := by
  have q := a.1.mid.scope
  have r := h.granted.space (a:=a.2.val.setting) h.valid
    q.reserve q.total h.span q.count
  exact record_limit r h.size

/-! Use the same terminal ticket for both the restored layer and the physical reply. -/
set_option maxHeartbeats 1300000 in
theorem Return.accept (h : Return j D l B) (r : MiddleRun.Reader F δ E) :
    let y := released a.1.x.1.pairs l B
    Center.admissible (a.2.val.setting,y) (shownMask a.2.val y) (200*a.1.N) ∧
    hasChange a.2.val y = (j.y.ticket e).2.1 ∧
    ∃ Y : Snap a.1,
      Correct δ E a (releasedReply r a.2.val (j.y.terminal e) y Y (j.price E)) := by
  have h₀ := allocations r.pos a.1
  obtain ⟨g,b,Y,w,u⟩ := Handback.accept (s:=a.2.val) (P:=due δ a)
    (R:=repairFee E a.1.u a.1.N)
    j.trip (permit a.2.val r.pos) j.zero j.motor j.first j.cert
    h.valid h.visible h.granted j.screen h.span h.log r.issuer r.solves
    h₀.1 (repair_pos ..) h₀.2.1
  exact ⟨⟨a.1.N,Nat.le_mul_of_pos_left _ (by decide),a.1.x.2.1,a.1.x.1.matrix,a.1.c,
    j.y.price,g⟩,b,Y,u,w⟩

end

/-! A change in the displayed marks activates the charged repair allowance. -/
section
variable {v : I → Visit F} {j : ∀ i, Job (v i) e} {l : I → Ordinary.Answer}
    {B : I → Ledger.Restore.Input F} {D : ∀ i, Selection (v i).1.x.1.pairs}

theorem redeemed (r : MiddleRun.Reader F δ E)
    (h : ∀ i, Return (j i) (D i) (l i) (B i)) :
    Redeem r v (fun i => released (v i).1.x.1.pairs (l i) (B i)) (fun i => (j i).price E) := by
  refine ⟨fun i => (j i).funded,fun i seen => ?_,fun i => ((h i).accept r).1⟩
  exact (j i).observed (((h i).accept r).2.1.symm.trans seen)

end

/-! Compose the two paid outputs of one quiet job with handback and repricing. -/
set_option maxHeartbeats 1100000 in
theorem finish (t : MiddleRun.Kit F δ E k) (v : I → Visit F)
    (j : ∀ i, Job (v i) t.machine) (l : I → Ordinary.Answer)
    (B : I → Ledger.Restore.Input F) (D : ∀ i, Selection (v i).1.x.1.pairs)
    (h : ∀ i, Return (j i) (D i) (l i) (B i))
    (term : Paced F (fun i => (v i).2.val.desk) (fun i => (j i).y.terminal t.machine)
      (fun i => (j i).B + due δ (v i)) (fun i => delay (v i)))
    (raw : Paced F (fun i => (v i).2.val.desk)
      (fun i => Feed.thin (released (v i).1.x.1.pairs (l i) (B i)))
      (fun i => (j i).B + due δ (v i)) (fun i => delay (v i))) :
    Serve δ E v (returnsFrom v) :=
  (redeemed t.reader h).serve
    (raw.mono (fun i => (j i).more)) (term.mono (fun i => (j i).more))
    (fun i => ((h i).accept t.reader).2.2)

end NR53.Branched.Rescan.Outer.MiddleRun.Quiet
