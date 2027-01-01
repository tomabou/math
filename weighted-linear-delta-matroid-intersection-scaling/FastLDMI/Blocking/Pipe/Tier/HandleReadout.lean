import FastLDMI.Blocking.Pipe.Tier.HandleAward

/-! Decode the physical board without a matrix argument. Each delayed handle is queried by its column and row using the current buffer. -/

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
abbrev TicketChart (d : Curve.Sizes) (D K : Type) :=
  Lite.Chart (Ticket D d.capacity) (Index d) (Address (Index d) K)

def Face.readout (v : Face d D K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side) (table : Buffer V W K)
    (lens : Aperture d.capacity V W) (b : TicketChart d D K) : Result (Display d D K) :=
  let p := lengthRun table.pending
  let a : Access (Index d) K :=
    ⟨p.value,fun j i => Chord.delayed table lens.rows (lens.cols j) i⟩
  let q := a.reconstruct (rowRoom h short) v.ordinary v.color b
  ⟨⟨q.value.1,q.value.2⟩,fields 10 + fields 7 + fields 3 + callWith 1 +
    p.cost + callWith 6 + q.cost + fields 2 + produce 2⟩

theorem readout_eq (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) {b : TicketChart d D K} (s : Resident b) :
    (visible a).readout h short z.table z.lens b =
      recoverChart h short z y ((interpret z.raw).chart b) := by
  let p : Access (Index d) K :=
    ⟨(lengthRun z.table.pending).value,
     fun j i => Chord.delayed z.table z.lens.rows (z.lens.cols j) i⟩
  have hp : p.Valid z.raw := by
    intro j i
    simp only [p,length_value]
    exact (read_raw z j i).symm
  simp only [Face.readout,recoverChart]
  rw [hp.reconstruct_ok (rowRoom h short) (visible a).ordinary (visible a).color s]
  rfl

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

