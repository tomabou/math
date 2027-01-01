import FastLDMI.Global.Concrete.Receipts

/-! # Using the paid records in every sparse trial -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section
namespace BandInput.Swift
variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

theorem seeds (a : Ready z y) :
    (installation z y).value.seeds =
      expectedLine (preparedZone z y) (installation z y).value.names y.live (blocks y) := by
  rw [installed]
  unfold blocks
  rw [a.ordinary]
  rfl

theorem masks (a : Ready z y) :
    (installation z y).value.masks = blocks y := by
  rw [installed];unfold blocks;rw [a.ordinary];rfl

/-- A paid `installation` provides all records of the chain used by `Perform`.
In every new prefix trial a traversal of the records suffices to obtain the
same state, with exactly the same initialization clock. No inverse of a map
or search for a preimage is used in an online step. -/
theorem paid_start (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) :
    let v := (installation z y).value
    let w := preparedZone z y
    let g := pilot h short a
    v.masks = blocks y ∧
    Lite.Supplied.Complete w (slotRoom h short) v.names y.live (blocks y) v.seeds ∧
    Lite.Supplied.start w v.names g.body v.seeds =
      some (Lite.Station.trainStart w v.names g.body) := by
  dsimp only
  rw [seeds a]
  exact ⟨masks a,Lite.Supplied.complete ..,Lite.Supplied.start_ok ..⟩

end BandInput.Swift

end
end FastLDMI.Blocking.Tree
