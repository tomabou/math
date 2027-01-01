import FastLDMI.Blocking.Pipe.Tier.LiteVisible

/-! The hidden matrix can be replaced by zero throughout the trial sequence, cold startup and final playback. Both clocks are preserved for arbitrary service implementations. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

variable {u v : Answer d D K}
open Lite.Hardware

def Face.Front (v : Face d D K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side)
    (p : Lite.Hardware.Backend (Index d) K (Ticket D d.capacity))
    (u : Answer d D K) (b : Result (List p.port.Table)) :=
  Session v.diag v.kit.value.names (v.pilot h short) p
    (Fuel.store d.capacity) d.trail v.labels u b

def Face.port (v : Face d D K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side) (s : Numeric.Service d.capacity V W K) :=
  Lite.Hardware.Backend.numeric (v.rowLayout h short) (numericOrder d.capacity)
    (Ticket D d.capacity) s

theorem public_pilot (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) :
    scrubPilot (pilot h short a) = (visible a).pilot h short :=
  scrub_assemble (w:=preparedZone z y) (rq:=slotRoom h short)
    (foundation h short a) (founded h short a) rfl

theorem visible_iff (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) (p : Lite.Hardware.Backend (Index d) K (Ticket D d.capacity))
    (b : Result (List p.port.Table)) :
    (visible a).Front h short p u b ↔
      Session y.data.base (publicSetup z y).value.names (pilot h short a) p
        (Fuel.store d.capacity) d.trail y.labels u b := by
  rw [←scrub_session (g:=pilot h short a),public_pilot]
  rfl

theorem Path.visible_run (f : Path z y u) {n : ℕ} {s : Numeric.Service d.capacity V W K}
    (ok : s.Valid n) (e : s.value = z.raw)
    (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side) (a : Ready z y) :
    (visible a).Front h short ((visible a).port h short s) u (Numeric.rounds s u.value.1) :=
  (visible_iff h short a _ _).mpr (f.online ok e h short a)

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

