import FastLDMI.Blocking.Pipe.Tier.LiteVisibleRun
import FastLDMI.Blocking.Pipe.Tier.LitePhysical

/-! For the implemented physical reader, execution up to delivery of the compressed strip reads no matrix handle except through the numeric service. The circuit and color passes then consume that strip. -/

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

theorem physicalReader_visible {p : Result (Solution d D K)}
    {s : Numeric.Service d.capacity V W K} {n : ℕ}
    (f : physicalReader.run z y p) (ok : s.Valid n) (e : s.value = z.raw)
    (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side) (a : Ready z y) :
    ∃ u b t, (visible a).Front h short ((visible a).port h short s) u
      (Numeric.rounds s p.value.request) ∧
      directBuilder.run z y u.value.2 b ∧ decoder.run z y b.value t ∧
      p = physicalValue z y u b t := by
  obtain ⟨_,_,_,x,i,j,rfl⟩ := f
  exact ⟨_,_,_,x.visible_run ok e h short a,i,j,rfl⟩

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

