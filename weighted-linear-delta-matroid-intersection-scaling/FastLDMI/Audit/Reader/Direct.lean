import FastLDMI.Audit.Reader.Proof

/-! Pointwise theorem for the direct service. The two published
allowances are upper bounds; no instructions are inserted to exhaust
them. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift.Wrapper
open Lite Wire.Tagged

set_option synthInstance.maxSize 2600

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}
    {v : Face d D K} {h : Curve.Balanced d} {short : d.levels*d.levels ≤ d.side}
    {s : Numeric.Service d.capacity V W K} {n : ℕ}

variable {A : Index d → Index d → K} {p : Result (Solution d D K)}

theorem direct (ok : s.Valid n) (et : s.buffer = z.table) (el : s.aperture = z.lens)
    (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) (j : (visible a).Agrees A) :
    physicalReader.run z y p ↔ ∃! x : Visit (present a A) h short s, Refines z y p x := by
  constructor
  · intro f
    obtain ⟨⟨_,_,g⟩,i⟩ := seeded_exact ok et el h short a A j
    obtain ⟨x,_,_⟩ := installed_iff.mp g
    obtain ⟨c,rfl⟩ := nested_match ok et el f a j x
    obtain ⟨_,r,k,t⟩ := (i x.billed x.tables).mp x.installed
    refine ⟨x,?_,fun y _ => y.unique x⟩
    exact ⟨x.ordered,c,visit_match a x,x.retained_value,r,front_limit a x,x.suffix_room,
      rfl,x.cheaper,k,t,transport t x.retained_value x.cheaper.le⟩
  · rintro ⟨x,t,_⟩
    exact t.original

theorem available (ok : s.Valid n) (et : s.buffer = z.table) (el : s.aperture = z.lens)
    (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) (j : (visible a).Agrees A) :
    ∃ p, physicalReader.run z y p ∧ ∃! x : Visit (present a A) h short s, Refines z y p x := by
  obtain ⟨p,t,_⟩ := physicalReader_ok.complete h short a
  exact ⟨p,t,(direct ok et el h short a j).mp t⟩

/-- With the actual prepared input, count the additional projection of
the diagonal record as well. No numerical table is paid for twice. -/
theorem prepared (ok : s.Valid n) (et : s.buffer = z.table) (el : s.aperture = z.lens)
    (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (a : Ready z y) (t : physicalReader.run z y p) :
    ∃! x : Visit (baseInput a).val h short s, Refines z y p x ∧
      clock x.nested ((baseInput a).text ++ x.start.text) < cpuTime z y x.answer ∧
      clock x.nested ((baseInput a).text ++ x.text) < p.cost := by
  have same : (visible a).Agrees y.data.base := by intro _ _ _ _ _;rfl
  obtain ⟨x,u,_⟩ := (direct ok et el h short a same).mp t
  refine ⟨x,⟨u,base_limit a x,?_⟩,fun v _ => v.unique x⟩
  rw [Visit.text,←List.append_assoc,clock_append]
  have i := base_limit a x
  have l := u.next
  rw [u.bill,physicalValue]
  dsimp only
  omega

end BandInput.Swift.Wrapper
end
end FastLDMI.Blocking.Tree
