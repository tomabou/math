import FastLDMI.Blocking.Pipe.Tier.HandleReadout

/-! The suffix reconstructs the circuit by moving addresses and decoding individual demanded cells. The observable result includes its full CPU time. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

open Lite Wire.Tagged
set_option synthInstance.maxSize 2500

def Face.rebuild (v : Face d D K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side) (u : Answer d D K) : Result (TicketChart d D K) :=
  Wire.Tagged.rebuild v.boardZone (slotRoom h short)
    (Bank.rows v.ordinary d.side d.levels) v.labels u.value.2

def Face.finish (v : Face d D K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side) (table : Buffer V W K)
    (lens : Aperture d.capacity V W) (u : Answer d D K) : Result (Solution d D K) :=
  let b := v.rebuild h short u
  let t := v.readout h short table lens b.value
  ⟨⟨u.value.1,t.value.choice,t.value.color⟩,u.cost+v.kit.cost+60+b.cost+t.cost+200⟩

theorem rebuild_eq (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) (u : Answer d D K) {b : Result (Plot d D K)}
    (f : directBuilder.run z y u.value.2 b) :
    b = Wire.Translation.project (interpret z.raw).chart ((visible a).rebuild h short u) := by
  obtain ⟨_,_,rfl⟩ := f
  exact rebuild_ok (visible a).boardZone z.raw (slotRoom h short) (blocks y) y.labels u.value.2

theorem finish_eq (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) (u : Answer d D K) {b : Result (Plot d D K)} {t : Result (Display d D K)}
    (f : directBuilder.run z y u.value.2 b) (g : decoder.run z y b.value t) :
    physicalValue z y u b t = (visible a).finish h short z.table z.lens u := by
  have e := rebuild_eq h short a u f
  subst b
  obtain ⟨_,_,rfl⟩ := g
  simp only [Face.finish]
  have s : Resident ((visible a).rebuild h short u).value :=
    resident (visible a).boardZone (slotRoom h short) (blocks y) y.labels u.value.2
  rw [readout_eq h short a s]
  rfl

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

