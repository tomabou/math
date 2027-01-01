import FastLDMI.Blocking.Pipe.Tier.PrimeSetup

/-! Both the online search and the circuit parser take their row maps and masks from the same installed kit. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

open Lite
set_option synthInstance.maxSize 2200

def Face.entry (v : Face d D K) (k : Loaded d K) :=
  v.fromRows k.ord (fun i => (k.codes i).2.1)

theorem Face.entry_eq (v : Face d D K) : v.entry v.load.value = v.boardZone :=
  v.install_table

theorem Face.row_ids (v : Face d D K) : v.load.value.ord = v.boardZone.plan.ord :=
  congrArg (fun w => w.plan.ord) v.entry_eq

theorem Face.copy_codes (v : Face d D K) :
    (fun i => (v.load.value.codes i).2.1) = v.boardZone.ports.copyTag :=
  congrArg (fun w => w.ports.copyTag) v.entry_eq

def Face.startOn (v : Face d D K) (ids : Index d → Label d) (cp : Label d → Label d)
    (k : Loaded d K)
    (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (p : Lite.Hardware.Backend (Index d) K (Ticket D d.capacity))
    (u : Answer d D K) (b : Result (List p.port.Table)) :=
  Supplied.Process (v.fromRows ids cp) (v.rowLayout h short) v.union v.diag
    k.masks k.seeds p (Fuel.store d.capacity) d.trail v.labels u b

def Face.beginTrial (v : Face d D K) (k : Loaded d K) :=
  v.startOn k.ord (fun i => (k.codes i).2.1) k

theorem Face.begin_iff (v : Face d D K)
    (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (p : Lite.Hardware.Backend (Index d) K (Ticket D d.capacity))
    (u : Answer d D K) (b : Result (List p.port.Table)) :
    v.beginTrial v.load.value h short p u b ↔ v.Front h short p u b := by
  rw [Face.beginTrial,v.row_ids,v.copy_codes,v.load_eq]
  exact v.paid_front_iff h short p u b

open Wire.Tagged in
def ResidentStore.emitUsing (r : ResidentStore d D K) (v : Face d D K)
    (ids : Index d → Label d) (cp : Label d → Label d)
    (k : Result (Loaded d K)) (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (s : Numeric.Service d.capacity V W K) : Result (Solution d D K) :=
  let b := Wire.Tagged.direct (addresses (Index d) K) (v.fromRows ids cp) (slotRoom h short)
    k.value.masks r.labels r.strip
  let t := v.readout h short s.buffer s.aperture b.value
  ⟨⟨r.decision,t.value.choice,t.value.color⟩,r.cpu+k.cost+60+b.cost+t.cost+200⟩

def ResidentStore.emitLoaded (r : ResidentStore d D K) (v : Face d D K)
    (k : Result (Loaded d K)) (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (s : Numeric.Service d.capacity V W K) :=
  r.emitUsing v k.value.ord (fun i => (k.value.codes i).2.1) k h short s

theorem ResidentStore.emit_eq (r : ResidentStore d D K) (v : Face d D K)
    (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (s : Numeric.Service d.capacity V W K) :
    r.emitLoaded v v.load h short s = r.finish v h short s := by
  rw [ResidentStore.emitLoaded,v.row_ids,v.copy_codes,v.load_eq]
  simp only [ResidentStore.emitUsing,v.kit_masks]
  rfl

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

