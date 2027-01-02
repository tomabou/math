import NR53.InitLabPeriodKinQuietJob
import NR53.WideLabService

/-! A quiet active desk provides the actual initial position of the paid trajectory. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.MiddleRun
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval Period Period.Bound
open Wedge Wedge.Spin Spin.Deferred
open scoped Classical symmDiff
open Renew
namespace Quiet
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {i : Call F} {s : Frame i} {a : Visit F}
  {δ : ℝ} {k : ℕ} {e : Stock.Engine F k δ}

set_option maxHeartbeats 1400000 in
theorem available (a : Visit F) (e : Stock.Engine F k δ) (kp : 32 ≤ k) (d : 0 < δ)
    (quiet : a.2.val.probe = false) : Nonempty (Job a e) := by
  let s := a.2.val
  have r := a.2.property
  have h := r.toCoherent
  obtain ⟨w,z⟩ := r.position
  let : NeZero (width s.clean) := occupied a
  have v := permit s d
  obtain ⟨o,x,g,costs,ready,turn,motor,first,zero,screen,_⟩ :=
    Projection.begin_kin (a:=s.setting) (z:=s.clean) (A:=a.1.x.1.matrix)
      (c:=a.1.c) (Y:=s.snap) (s:=s.motor) (j:=w) (M:=200*a.1.N)
      (slots:=s.sheet) h.clean_now h.clean_space (Broad.supports h.now h.room)
      (Broad.broad h.now) h.clean_ink h.shelf le_rfl (enough k δ)
      (le_max_left _ _) kp d v.medium quiet z h.size h.selected h.active h.marks
  obtain ⟨y,B,J,trip,cert⟩ := x.run v e
  exact ⟨⟨o,x,y,B,J,g,costs,ready,turn,motor,first,zero,screen,trip,cert⟩⟩

theorem Job.ticket (j : Job a e) : Shipment.ticket a.2.val.setting a.2.val.clean a.1.N :=
  j.backing.hidden

theorem Job.launch (j : Job a e) :
    Kit.Ready (Shipment.beginTurn a.2.val.setting a.2.val.clean a.2.val.sheet).kit
      (a.1.u^2) a.1.N := by
  rw [← j.turn]
  exact j.ready

/-! Charge projection, slot lookup and the initial journal as one program on the desk. -/
section
variable {v : I → Visit F}

set_option maxHeartbeats 1300000 in
theorem start (d : 0 < δ) (de : δ ≤ 1/2) (j : ∀ i, Job (v i) e) :
    Paced F (fun i => (v i).2.val.desk) (fun i => (j i).x.entry)
      (fun i => due δ (v i)) (fun i => delay (v i)) := by
  let s i := (v i).2.val
  have c (i : I) := (v i).2.property.toCoherent
  have z := Shipment.start_turn (a₀:=fun i => (s i).setting) (z₀:=fun i => (s i).clean)
    (s₀:=fun i => (s i).sheet) (N₁:=fun i => (v i).1.N)
    d (fun i => (c i).clean_space) (fun i => (c i).shelf) de
    (fun i => (j i).ticket) (fun i => Booking.markers (c i).clean_now) (fun i => (j i).launch)
  have t := Phys.Uncut.Timeline.Track.Wide.scale_delay (P:=fun i => delay (v i)) z 17
    (fun i => Nat.mul_le_mul_left _ (logFactor_mono (Nat.le_mul_of_pos_left _
      (by decide : 0 < 200))))
  have u := Paced.input (F:=F) (a:=fun i => (s i).desk)
    (T:=fun i => due δ (v i)) (Q:=fun i => delay (v i))
  refine ((u.fst.fst.seq t).pair u.snd).congr ?_
  intro i
  unfold Kin.entry
  rw [(j i).turn,(j i).motor]
  rfl

end

end Quiet

end NR53.Branched.Rescan.Outer.MiddleRun
