import FastLDMI.Blocking.Pipe.Tier.PrimeReset

/-! The same setup billed by the physical reader provides the masks, inverse arrays and zero-filled records for every hardware reset. -/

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

theorem Face.ordinary_eq (v : Face d D K) : v.live \ v.sources = v.ordinary := by
  rw [v.union,union_sdiff_left,sdiff_eq_self_of_disjoint v.split.symm]

theorem Face.kit_masks (v : Face d D K) :
    v.kit.value.masks = Bank.rows v.ordinary d.side d.levels := by
  simp only [Face.kit,Setup.compile_value,Setup.canonical,v.ordinary_eq]

theorem Face.kit_records (v : Face d D K) :
    v.kit.value.seeds = expectedLine (Station.use v.boardZone 0)
      v.kit.value.names v.live (Bank.rows v.ordinary d.side d.levels) := by
  simp only [Face.kit,Setup.compile_value,Setup.canonical,v.ordinary_eq]
  rfl

theorem Face.installed (v : Face d D K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side) :
    Supplied.Complete (Station.use v.boardZone 0) (slotRoom h short)
      v.kit.value.names v.live v.kit.value.masks v.kit.value.seeds := by
  rw [v.kit_masks,v.kit_records]
  exact Supplied.complete ..

theorem Face.paid_reset (v : Face d D K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side) :
    Supplied.resetRows v.diag (v.pilot h short) (Ticket D d.capacity)
      v.kit.value.masks v.kit.value.seeds =
        some (Hardware.warmup v.diag v.kit.value.names (v.pilot h short) (Ticket D d.capacity)) := by
  rw [v.kit_masks,v.kit_records]
  exact Supplied.resetRows_eq ..

theorem paid_warmup (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) :
    let e := (publicSetup z y).value
    let w := Station.use (preparedZone z y) 0
    let g := pilot h short a
    e.masks = blocks y ∧
    Supplied.Complete w (slotRoom h short) e.names y.live e.masks e.seeds ∧
    Supplied.resetRows y.data.base g (Ticket D d.capacity) e.masks e.seeds =
      some (Hardware.warmup y.data.base e.names g (Ticket D d.capacity)) := by
  refine ⟨(visible a).kit_masks,(visible a).installed h short,?_⟩
  have m : (publicSetup z y).value.masks = blocks y := (visible a).kit_masks
  have e : (publicSetup z y).value.seeds = expectedLine (Station.use (preparedZone z y) 0)
      (publicSetup z y).value.names y.live (blocks y) := (visible a).kit_records
  rw [m,e]
  exact Supplied.resetRows_eq ..

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

