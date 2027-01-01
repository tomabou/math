import FastLDMI.Blocking.Pipe.Tier.PrimeLoaded

/-! The kit is built once. Its masks and row tables are shared by all charged trials, the replay and the decoder. The setup cost appears once in the CPU result. -/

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

def Face.Seeded (v : Face d D K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side) (s : Numeric.Service d.capacity V W K)
    (p : Result (Solution d D K)) (m : Result (List (Numeric.Table d.capacity K))) :=
  let k := v.load
  ∃ u, v.beginTrial k.value h short (v.port h short s) u m ∧
    ∃ r : ResidentStore d D K, r.Represents v u ∧ p = r.emitLoaded v k h short s

variable {p p' : Result (Solution d D K)} {s : Numeric.Service d.capacity V W K}
    {n : ℕ} {h : Curve.Balanced d} {short : d.levels*d.levels ≤ d.side}
    {v : Face d D K} {m m' : Result (List (Numeric.Table d.capacity K))}

theorem Face.seeded_iff : v.Seeded h short s p m ↔ v.Stored h short s p m := by
  simp only [Seeded,Stored,begin_iff,ResidentStore.emit_eq]

theorem Face.Seeded.unique (a : v.Seeded h short s p m)
    (b : v.Seeded h short s p' m') : p = p' ∧ m = m' :=
  Stored.unique (seeded_iff.mp a) (seeded_iff.mp b)

theorem seeded_exact (ok : s.Valid n) (et : s.buffer = z.table) (el : s.aperture = z.lens)
    (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side) (a : Ready z y)
    (A : Index d → Index d → K) (j : (visible a).Agrees A) :
    let v : Face d D K := {visible a with diag := A}
    (∃ p m, v.Seeded h short s p m) ∧
    ∀ p m, v.Seeded h short s p m ↔
      physicalReader.run z y p ∧ m = Numeric.rounds s p.value.request ∧
        ∃ out, Report z y.live p out := by
  simp only [Face.seeded_iff]
  exact storage_exact ok et el h short a A j

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

