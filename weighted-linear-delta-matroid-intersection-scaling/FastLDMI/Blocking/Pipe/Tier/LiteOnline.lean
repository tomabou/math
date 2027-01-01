import FastLDMI.Blocking.Pipe.Tier.LitePhysicalService

/-! End-to-end online interpretation with one concrete service. The numeric result list and its clock are obtained from the callbacks made by the scalar execution itself. -/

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

variable {c : Builder} {r : Decoder} {p p' : Result (Solution d D K)}
    {s : Numeric.Service d.capacity V W K} {n : ℕ}
    {h : Curve.Balanced d} {short : d.levels*d.levels ≤ d.side} {a : Ready z y}
    {m m' : Result (List (Numeric.Table d.capacity K))}

def Online (c : Builder) (r : Decoder) (z : BandInput d V W D K) (y : Prepared d D K)
    (s : Numeric.Service d.capacity V W K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side) (a : Ready z y)
    (p : Result (Solution d D K)) (m : Result (List (Numeric.Table d.capacity K))) :=
  ∃ u b e, Session y.data.base (publicSetup z y).value.names (pilot h short a)
    (Lite.Hardware.Backend.numeric (pilot h short a).base (preparedZone z y).plan.row
      (Ticket D d.capacity) s) (Fuel.store d.capacity) d.trail y.labels u m ∧
    c.run z y u.value.2 b ∧ r.run z y b.value e ∧ p = physicalValue z y u b e

theorem Online.uniqueness (b : Builds c) (e : Restores r)
    (f : Online c r z y s h short a p m) (k : Online c r z y s h short a p' m') :
    p = p' ∧ m = m' := by
  obtain ⟨_,_,_,u,i,j,rfl⟩ := f
  obtain ⟨_,_,_,v,l,o,rfl⟩ := k
  obtain ⟨eq,rfl⟩ := u.unique v
  cases eq
  cases b.unique i l
  cases e.unique j o
  exact ⟨rfl,rfl⟩

theorem Direct.online (f : Direct c r z y p)
    (ok : s.Valid n) (e : s.value = z.raw)
    (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side) (a : Ready z y) :
    Online c r z y s h short a p (Numeric.rounds s p.value.request) := by
  obtain ⟨_,_,_,u,i,j,rfl⟩ := f
  exact ⟨_,_,_,u.online ok e h short a,i,j,rfl⟩

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

