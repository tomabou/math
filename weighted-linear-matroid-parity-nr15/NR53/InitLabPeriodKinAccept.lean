import NR53.InitLabPeriodKinRedeem
import NR53.LapwingCycleStep

/-! The terminal report and the newly marked surface determine the next boundary frame. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.MiddleRun
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval Period Period.Bound
open Wedge Wedge.Spin Spin.Deferred
open scoped Classical symmDiff
open Renew Period.Stock.Meter
namespace Handback
variable {F : Type} [Field F] [DecidableEq F] {V : Type} [Fintype V] [DecidableEq V]
  {n : ℕ} [NeZero n] {i : Call F} {s : Frame i}
  {o : Ledger.Atlas F V n i.x.1.rows i.x.1.pairs}
  {δ P R B : ℝ} {k K M rank H : ℕ} {e : Stock.Engine F k δ}
  {x y : Kin o i.x.1.matrix i.c (Rescan.marked s.setting) (Rescan.visible s.setting)
    (Projection.params s.setting) δ k K M i.N rank H i.x.2.1}
  {Y : Snap i} {q : NR53.Counts} {m : Mem Bool} {u : State F}

def fees (i : Call F) (u : State F) := recoverFees i.x.1.pairs (Feed.thin u)

def next (i : Call F) (d : Turn.Driver.Terminal F) (m : Mem Bool) (u : State F) (Y : Snap i) :
    Frame i :=
  ⟨u,(Turn.Driver.stamp d (fees i u)).1,m,Y⟩

def stop (i : Call F) (d : Turn.Driver.Terminal F) (u : State F) :=
  (Turn.Driver.stamp d (fees i u)).2

theorem coherent (s : Frame i)
    (y : Kin o i.x.1.matrix i.c (Rescan.marked s.setting) (Rescan.visible s.setting)
      (Projection.params s.setting) δ k K M i.N rank H i.x.2.1)
    (e : Stock.Engine F k δ)
    (h : Kin.Matches (Center.adjust s.setting m) i.x.1.matrix i.c Y i.N u) :
    Coherent (next i (y.terminal e) m u Y) :=
  ⟨h.selected,h.active,h.marks,h.now,h.room,h.light,h.depth,h.labels,y.stamped_size e _⟩

/-! The physical stop flag chooses a ready outer state or another valid middle position. -/
theorem restart
    (v : Kin.CanRun i.x.1.matrix (Rescan.visible s.setting) (Projection.params s.setting) δ)
    (l : y.Receipt e Y q)
    (h : Kin.Matches (Center.adjust s.setting m) i.x.1.matrix i.c Y i.N u)
    (a : stop i (y.terminal e) u = false) :
    y.exit e = 0 ∧ Active (next i (y.terminal e) m u Y) := by
  obtain ⟨zero,pos⟩ := l.restart v (fees i u) (recovered_fee h.now) a
  exact ⟨zero,coherent s y e h,pos⟩

theorem ended
    (v : Kin.CanRun i.x.1.matrix (Rescan.visible s.setting) (Projection.params s.setting) δ)
    (l : y.Receipt e Y q)
    (h : Kin.Matches (Center.adjust s.setting m) i.x.1.matrix i.c Y i.N u)
    (a : stop i (y.terminal e) u = true) :
    y.exit e = 1 ∧ Ended (next i (y.terminal e) m u Y) := by
  obtain ⟨one,_,r,d,g⟩ := l.outer v (fees i u) a
  exact ⟨one,coherent s y e h,r,d,g⟩

/-! Charge the complete trajectory to a single boundary step and retain the exit bit computed by the program. -/
theorem passage
    (trip : x.Trip y e B)
    (v : Kin.CanRun i.x.1.matrix (Rescan.visible s.setting) (Projection.params s.setting) δ)
    (zero : x.turn.kit.tick = 0) (motor : x.motor = s.motor) (first : x.before = s.snap)
    (l : y.Receipt e Y q)
    (h : Kin.Matches (Center.adjust s.setting m) i.x.1.matrix i.c Y i.N u)
    (p : 1 ≤ P) (r : 0 ≤ R) (reserve : (↑(limit i.u+i.N : ℕ) : ℝ) ≤ P) :
    let C := B + P + Stock.surcharge (y.ticket e)*R
    Passage δ M P R s (next i (y.terminal e) m u Y) (stop i (y.terminal e) u) C ∧ P ≤ C := by
  have more : P ≤ B + P + Stock.surcharge (y.ticket e)*R :=
    (le_add_of_nonneg_left (zero_le_one.trans trip.funds)).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) r))
  have resume := restart (s:=s) v l h
  have exit := ended (s:=s) v l h
  refine ⟨⟨fun b => (resume b).2,fun b => (exit b).2,?_,?_,p.trans more,reserve.trans more⟩,more⟩
  · intro a b
    apply trip.unfinished l (fees i u)
    · rw [motor]; exact a
    rw [first]
    exact b
  obtain ⟨t,w,z⟩ := trip.account v zero l
  have a := z P R
  have same : y.exit e = (stop i (y.terminal e) u).toNat := by
    cases b : stop i (y.terminal e) u with
    | false => exact (resume b).1
    | true => exact (exit b).1
  rw [same] at w a
  rw [first] at a
  exact ⟨t,w,a⟩

/-! A restored file agreeing on the visible window suffices for a complete middle boundary transition. -/
section
open Ledger.Restore Repair.Actual Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}
  {J D : Selection i.x.1.pairs} {l : Ordinary.Answer} {raw : Ledger.Restore.Input F}

set_option maxHeartbeats 1000000 in
theorem accept
    (trip : x.Trip y e B)
    (v : Kin.CanRun i.x.1.matrix (Rescan.visible s.setting) (Projection.params s.setting) δ)
    (zero : x.turn.kit.tick = 0) (motor : x.motor = s.motor) (first : x.before = s.snap)
    (cert : y.Certified e J)
    (f : Feasible i.x.1.matrix (markedCost i.c (Rescan.marked s.setting))
      y.price D (y.after e))
    (b : D ∩ o.visible = J ∩ o.visible)
    (g : Granted i.x.1.matrix (markedCost i.c (Rescan.marked s.setting)) y.price
      D o.visible (y.after e) l raw (4*i.u^4+2) (8*i.u^2))
    (screen : Rescan.visible (screened s.setting (Broad.clean s.setting s.data)) =
      Rescan.visible s.setting ∩ o.visible)
    (span : 13*(raw.2.2.1.width+1) ≤ i.N) (log : raw.2.2.1.count ≤ 152*i.N*logFactor i.N)
    (issuer : Issuer F) (solves : Repair.Actual.Forest.Solves solver)
    (p : 1 ≤ P) (r : 0 ≤ R) (reserve : (↑(limit i.u+i.N : ℕ) : ℝ) ≤ P) :
    let z := Broad.clean s.setting s.data
    let u₀ := released i.x.1.pairs l raw
    let m := fresh (screened s.setting z) u₀
    let u := Kin.presented solver s.setting z u₀
    let C := B + P + Stock.surcharge (y.ticket e)*R
    Center.Enter s.setting u₀ m i.N i.x.1.matrix i.c y.price ∧
      observeNow (screened s.setting z) u₀ = (y.ticket e).2.1 ∧
      ∃ Y : Snap i, Passage δ M P R s (next i (y.terminal e) m u Y)
        (stop i (y.terminal e) u) C ∧ P ≤ C := by
  obtain ⟨Y,q,_,_,l₀,t,w,h⟩ := cert.redeem (a:=s.setting) (z:=Broad.clean s.setting s.data)
    v f b g screen i.mid.scope.reserve span i.mid.scope.count log issuer solves
  exact ⟨t,w,Y,passage (s:=s) trip v zero motor first l₀ h p r reserve⟩

end

end Handback

end NR53.Branched.Rescan.Outer.MiddleRun
