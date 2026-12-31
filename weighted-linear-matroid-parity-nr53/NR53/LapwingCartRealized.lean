import NR53.LapwingCollectProgram
import NR53.InitLabPeriodKinQuietSupply
import NR53.WideLabCartonLines

/-! Use the chosen pairs of this exact physical correction in both the recovered solution and the costed handback. -/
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
open Ledger.Restore.Pricing
variable {j : Job a e}

section
variable (t : MiddleRun.Kit F δ E k) (v : I → Visit F)
  (jobs : ∀ i, Job (v i) t.machine) (raw : I → Ledger.Restore.Input F)

def Job.solution (j : Job a e) (solver : Code F (Blocks.Task F) IDs) :=
  chosen a.1.x.1.pairs (j.corrected solver).1

theorem completed (h : ∀ i, Packed (jobs i) ((jobs i).solution t.solver)
      ((jobs i).corrected t.solver) (raw i))
    (d : Paced F (returnsFrom v) (fun i => (jobs i).y.terminal t.machine)
      (fun i => (jobs i).B + due δ (v i)) (route v))
    (g : Paced F (returnsFrom v) raw
      (fun i => (jobs i).B + due δ (v i)) (route v)) :
    Serve δ E v (returnsFrom v) := by
  have f := Job.supply jobs t.cover t.reader.pos t.reader.small
  have w := completed_program v jobs (fun i => (jobs i).corrected t.solver)
    raw (fun i => (jobs i).solution t.solver) t.reader.pos t.reader.small h
    (f.snd.snd.snd.snd.pair g)
  exact finish t v jobs _ raw _ (fun i => (h i).toReturn) d w

end

/-! Reassemble the exact numerical request from the terminal packet, without reviving the earlier directory. -/
section
open Ledger.Masks
variable {solver : Code F (Blocks.Task F) IDs}

def Job.cart (j : Job a e) (solver : Code F (Blocks.Task F) IDs) : Carton F :=
  let s := a.2.val
  let d := Shipment.desk s.setting s.clean j.journal j.panel
  let y := Shipment.output s.setting s.clean j.journal j.panel solver
  (((cabinet s.clean,entryTables s.setting s.clean,s.clean.2.1.2.1.1),d),j.panel,y.2)

def coldCart (b : Carton F) : Carton F := ((b.1.1,b.desk.blank),b.2)

def Job.raw (j : Job a e) (solver : Code F (Blocks.Task F) IDs) :=
  (j.cart solver).present a.1.x.1.rows a.1.x.1.pairs (j.corrected solver)

set_option maxHeartbeats 1000000 in
theorem cold_present (b : Carton F) (l : Ordinary.Answer) (r p : ℕ) :
    (coldCart b).present r p l = b.present r p l := rfl

theorem physical_pc (t : MiddleRun.Kit F δ E k)
    {v : I → Visit F} (jobs : ∀ i, Job (v i) t.machine) :
    Paced F (returnsFrom v)
      (fun i => (coldCart ((jobs i).cart t.solver)).physical)
      (fun i => (jobs i).B + due δ (v i)) (route v) := by
  have p := Job.supply jobs t.cover t.reader.pos t.reader.small
  exact p.fst.pair (p.snd.fst.pair p.snd.snd.snd.fst)

/-! Translate the restored package and the numerical solution reported by uniform selection into the return invariant. -/
section
variable (t : MiddleRun.Kit F δ E k)
  {a : Visit F} (j : Job a t.machine)

def Realized : Prop :=
  let B := j.raw t.solver
  let m := j.corrected t.solver
  let d := j.solution t.solver
  Granted a.1.x.1.matrix (markedCost a.1.c (Rescan.marked a.2.val.setting))
    j.y.price d j.o.visible (j.y.after t.machine) m B (4*a.1.u^4+2) (8*a.1.u^2) ∧
  B.2.2.1.width = j.panel.width ∧ B.2.2.1.count ≤ 200*a.1.N ∧
  B.2.2.1.cuts.1 ≤ 256*a.1.u^12

theorem Job.labels_fit (j : Job a e) (solver : Code F (Blocks.Task F) IDs) :
    let B := j.raw solver
    B.1.size+B.1.pairs+B.1.rows ≤ 3*a.1.N := by
  change j.panel.width+a.1.x.1.pairs+a.1.x.1.rows ≤ _
  have := j.panel_span
  have := a.1.mid.scope.count
  omega

theorem pack_return (z : Realized t j) :
    Packed j (j.solution t.solver) (j.corrected t.solver) (j.raw t.solver) := by
  obtain ⟨g,w,c,h⟩ := z
  obtain ⟨f,b,_⟩ := j.correction t.cover t.reader.pos
  exact ⟨⟨f,b,g,by rw [w]; exact j.panel_span,c⟩,h,j.labels_fit _⟩

end

end

end NR53.Branched.Rescan.Outer.MiddleRun.Quiet
