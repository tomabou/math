import FastLDMI.Blocking.Pipe.Tier.PrimeProcess

/-! The paid implementation gives the session of the original reader for every backend, including the reset in sealResult. -/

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

variable {u : Answer d D K}

def Face.PaidFront (v : Face d D K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side)
    (p : Lite.Hardware.Backend (Index d) K (Ticket D d.capacity))
    (u : Answer d D K) (b : Result (List p.port.Table)) :=
  let setup := v.kit.value
  Supplied.Process v.boardZone (v.rowLayout h short) v.union v.diag
    setup.masks setup.seeds p (Fuel.store d.capacity) d.trail v.labels u b

theorem Face.paid_front_iff (v : Face d D K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side)
    (p : Lite.Hardware.Backend (Index d) K (Ticket D d.capacity))
    (u : Answer d D K) (b : Result (List p.port.Table)) :
    v.PaidFront h short p u b ↔ v.Front h short p u b := by
  have e : v.kit.value.seeds = expectedLine (Station.use v.boardZone 0)
      v.kit.value.names v.live v.kit.value.masks := by
    rw [v.kit_masks]
    exact v.kit_records
  exact Supplied.process_iff (w:=v.boardZone) (rq:=slotRoom h short) (v.rowLayout h short)
    v.union rfl v.diag v.kit.value.names _ _ v.kit_masks e p _ _ _ u b

theorem paid_session_iff (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) (p : Lite.Hardware.Backend (Index d) K (Ticket D d.capacity))
    (u : Answer d D K) (b : Result (List p.port.Table)) :
    (visible a).PaidFront h short p u b ↔
      Hardware.Session y.data.base (publicSetup z y).value.names (pilot h short a) p
        (Fuel.store d.capacity) d.trail y.labels u b :=
  ((visible a).paid_front_iff h short p u b).trans (visible_iff h short a p b)

theorem paid_path_iff :
    Path z y u ↔ ∃ h short, ∃ a : Ready z y,
      ∀ p : Lite.Hardware.Backend (Index d) K (Ticket D d.capacity),
        p.Valid (pilot h short a).base (preparedZone z y).plan.row z.raw →
        (visible a).PaidFront h short p u (Numeric.walk p.invoice u.value.1.record) := by
  simp only [Path,paid_session_iff]

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

