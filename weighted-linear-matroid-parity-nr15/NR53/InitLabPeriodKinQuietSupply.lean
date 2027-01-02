import NR53.InitLabPeriodKinQuietRun
import NR53.LapwingFreightReceipt
import NR53.LapwingFreightPacket
import NR53.LapwingRestoreHandoff

/-! Decode only the last report and apply the retained archive to that exact reversal. -/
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
namespace Job

section
variable {solver : Code F (Blocks.Task F) IDs} {c : ℕ}

def journal (j : Job a e) := (j.y.turnAt.reversal e).book.run
def panel (j : Job a e) := (j.y.turnAt.reversal e).next

def packet (j : Job a e) (solver : Code F (Blocks.Task F) IDs) :=
  Shipment.packet a.2.val.setting a.2.val.clean j.journal j.panel solver (j.y.result e)

theorem contents (j : Job a e) :
    Shipment.finalFields (j.y.terminal e).1.1 = (j.journal,j.panel,j.y.result e) :=
  Shipment.final_fields j.trip.stopped

theorem handoff (j : Job a e) (alg : Blocks.UniformCover δ solver c) (p : 0 < δ) :
    Shipment.permit a.2.val.setting a.2.val.clean j.journal j.panel solver c a.1.N δ ∧
    Ledger.Handoff j.o a.1.x.1.matrix (markedCost a.1.c (Rescan.marked a.2.val.setting))
      j.y.price j.J (j.y.result e) j.panel j.journal (j.y.count+1) solver
      (Shipment.desk a.2.val.setting a.2.val.clean j.journal j.panel)
      (Shipment.output a.2.val.setting a.2.val.clean j.journal j.panel solver) := by
  obtain ⟨step,rk,pins⟩ := j.cert.margins
  exact j.cert.archived.handoff j.backing step rk pins p alg

end

/-! Pay for decoding, shipment and the mask correction inside the same period's budget. -/
section
variable {solver : Code F (Blocks.Task F) IDs} {c : ℕ} {v : I → Visit F}

theorem rate (j : Job a e) : due δ a ≤ j.B + due δ a :=
  le_add_of_nonneg_left (zero_le_one.trans j.trip.funds)

theorem reports (j : ∀ i, Job (v i) e) (p : 0 < δ) (d : δ ≤ 1/2) :
    Paced F (fun i => (v i).2.val.desk)
      (fun i => ((j i).journal,(j i).panel,(j i).y.result e))
      (fun i => (j i).B + due δ (v i)) (fun i => delay (v i)) := by
  have b : Budget (fun i => (j i).B + due δ (v i)) :=
    fun i => (allocations p (v i).1).1.trans ((j i).rate)
  exact ((program p d j).fst.fst.thenFixed Shipment.fixed_fields b).congr fun i => (j i).contents

set_option maxHeartbeats 1200000 in
theorem supply (j : ∀ i, Job (v i) e) (alg : Blocks.UniformCover δ solver c)
    (p : 0 < δ) (d : δ ≤ 1/2) :
    Paced F (fun i => (v i).2.val.desk) (fun i => (j i).packet solver)
      (fun i => (j i).B + due δ (v i)) (fun i => delay (v i)) := by
  let s i := (v i).2.val
  have a (i : I) := (v i).2.property.toCoherent
  have z := Shipment.supply (a₀:=fun i => (s i).setting) (z₀:=fun i => (s i).clean)
    (s₀:=fun i => (s i).sheet) (N₁:=fun i => (v i).1.N)
    (v₀:=fun i => (j i).journal) (y₀:=fun i => (j i).panel)
    p (fun i => (a i).clean_space) (fun i => (a i).shelf) d
    (fun i => ((j i).handoff alg p).1) (fun i => (j i).y.result e)
  have t := Phys.Uncut.Timeline.Track.Wide.scale_delay (P:=fun i => delay (v i)) z 17
    (fun i => Nat.mul_le_mul_left _ (logFactor_mono (Nat.le_mul_of_pos_left _
      (by decide : 0 < 200))))
  have u := Paced.input (F:=F) (a:=fun i => (s i).desk)
    (T:=fun i => (j i).B + due δ (v i)) (Q:=fun i => delay (v i))
  exact (u.fst.fst.pair (reports j p d)).seq (t.mono (fun i => (j i).rate))

end

/-! Recover the chosen basis and the unchanged singleton mask from the physical report. -/
section
variable {solver : Code F (Blocks.Task F) IDs} {c : ℕ}

def corrected (j : Job a e) (solver : Code F (Blocks.Task F) IDs) : Ordinary.Answer :=
  (j.packet solver).2.2.2.2

set_option maxHeartbeats 1000000 in
theorem correction (j : Job a e) (alg : Blocks.UniformCover δ solver c) (p : 0 < δ) :
    let w := markedCost a.1.c (Rescan.marked a.2.val.setting)
    let D := chosen a.1.x.1.pairs (j.corrected solver).1
    Feasible a.1.x.1.matrix w j.y.price D (j.y.after e) ∧
      D ∩ j.o.visible = j.J ∩ j.o.visible ∧ cost w D = cost w j.J := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r⟩ := (j.handoff alg p).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := r
  exact ⟨h.feasible,h.untouched,h.value⟩

end

/-! The last ledger embedding pays for all retained columns of the outgoing panel. -/
theorem width_le (j : Job a e) : j.panel.width ≤ width a.2.val.clean := by
  obtain ⟨_,emb,_⟩ := j.cert.archived.current.data
  have b := Fintype.card_le_of_injective emb emb.injective
  rw [Fintype.card_fin,Fintype.card_fin] at b
  exact b

theorem panel_span (j : Job a e) : 13*(j.panel.width+1) ≤ a.1.N :=
  (Nat.mul_le_mul_left 13 (Nat.add_le_add_right j.width_le 1)).trans
    a.2.property.toCoherent.clean_space.span

end Job
end Quiet

end NR53.Branched.Rescan.Outer.MiddleRun
