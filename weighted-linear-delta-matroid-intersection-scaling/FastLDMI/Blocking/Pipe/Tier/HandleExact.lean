import FastLDMI.Blocking.Pipe.Tier.HandleObserved

/-! The concrete execution is total on valid inputs. Its unique output satisfies all semantic, ordering and volume guarantees, and it uses exactly the numeric trace and CPU count advertised by the reader. -/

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

theorem tagged_exact {s : Numeric.Service d.capacity V W K} {n : ℕ}
    (ok : s.Valid n) (et : s.buffer = z.table) (el : s.aperture = z.lens)
    (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side) (a : Ready z y)
    (A : Index d → Index d → K) (j : (visible a).Agrees A) :
    let v : Face d D K := {visible a with diag := A}
    (∃ p m, v.Execution h short s p m) ∧
    ∀ p m, v.Execution h short s p m ↔
      physicalReader.run z y p ∧ m = Numeric.rounds s p.value.request ∧
        ∃ out, Report z y.live p out := by
  obtain ⟨p,f,b⟩ := physicalReader_ok.complete h short a
  have g := physicalReader_tagged f ok et el h short a A j
  refine ⟨⟨_,_,g⟩,fun q m => ⟨fun k => ?_,fun c => ?_⟩⟩
  · obtain ⟨rfl,rfl⟩ := g.unique k
    exact ⟨f,rfl,b⟩
  rw [c.2.1]
  exact physicalReader_tagged c.1 ok et el h short a A j

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

