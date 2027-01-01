import FastLDMI.Blocking.Pipe.Tier.HandleExact

/-! The writer and reader of resident rows share the same storage.
Tag interpretation is confined to a representation predicate. The
suffix below consumes the stored lists directly. -/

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


structure ResidentStore (d : Curve.Sizes) (D K : Type) where
  labels : List (Bid (Ticket D d.capacity) (Index d) (Address (Index d) K))
  strip : Lite.Compact (Index d) (Label d) (Address (Index d) K)
  decision : Decision (Index d) (Ticket D d.capacity)
  cpu : ℕ

/-- Logical view of the resident pointer fields in an input label and
in the recorded strip. The constant tag denotes one address. -/
def ResidentStore.Represents (r : ResidentStore d D K)
    (v : Face d D K) (u : Answer d D K) : Prop :=
  r.labels = v.labels.map (stored (Index d) K).bid ∧
  r.strip = (stored (Index d) K).compact u.value.2 ∧
  r.decision = u.value.1 ∧ r.cpu = u.cost

def ResidentStore.finish (r : ResidentStore d D K) (v : Face d D K)
    (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (s : Numeric.Service d.capacity V W K) : Result (Solution d D K) :=
  let b := Wire.Tagged.direct (addresses (Index d) K) v.boardZone (slotRoom h short)
    (Bank.rows v.ordinary d.side d.levels) r.labels r.strip
  let t := v.readout h short s.buffer s.aperture b.value
  ⟨⟨r.decision,t.value.choice,t.value.color⟩,r.cpu+v.kit.cost+60+b.cost+t.cost+200⟩

def Face.Stored (v : Face d D K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side) (s : Numeric.Service d.capacity V W K)
    (p : Result (Solution d D K)) (m : Result (List (Numeric.Table d.capacity K))) :=
  ∃ u, v.Front h short (v.port h short s) u m ∧
    ∃ r : ResidentStore d D K, r.Represents v u ∧ p = r.finish v h short s

variable {p p' : Result (Solution d D K)} {s : Numeric.Service d.capacity V W K}
    {n : ℕ} {h : Curve.Balanced d} {short : d.levels*d.levels ≤ d.side}
    {v : Face d D K} {m m' : Result (List (Numeric.Table d.capacity K))}

theorem Face.stored_iff : v.Stored h short s p m ↔ v.Execution h short s p m := by
  constructor
  · rintro ⟨u,f,⟨bs,t,q,c⟩,⟨eb,et,eq,ec⟩,rfl⟩
    change bs = _ at eb
    change t = _ at et
    change q = _ at eq
    change c = _ at ec
    subst bs t q c
    exact ⟨u,f,rfl⟩
  · rintro ⟨u,f,rfl⟩
    exact ⟨u,f,⟨_,_,_,_⟩,⟨rfl,rfl,rfl,rfl⟩,rfl⟩

theorem Face.Stored.unique (a : v.Stored h short s p m)
    (b : v.Stored h short s p' m') : p = p' ∧ m = m' :=
  Execution.unique (stored_iff.mp a) (stored_iff.mp b)

theorem storage_exact (ok : s.Valid n) (et : s.buffer = z.table) (el : s.aperture = z.lens)
    (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side) (a : Ready z y)
    (A : Index d → Index d → K) (j : (visible a).Agrees A) :
    let v : Face d D K := {visible a with diag := A}
    (∃ p m, v.Stored h short s p m) ∧
    ∀ p m, v.Stored h short s p m ↔
      physicalReader.run z y p ∧ m = Numeric.rounds s p.value.request ∧
        ∃ out, Report z y.live p out := by
  simp only [Face.stored_iff]
  exact tagged_exact ok et el h short a A j

end BandInput.Swift
end
end FastLDMI.Blocking.Tree
