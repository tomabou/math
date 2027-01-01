import FastLDMI.Blocking.Pipe.Tier.HandleAssemble

/-! An execution uses the visible face and a numeric service alone. The output pair records both the CPU clock and the numeric clock with its delivered tables. -/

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

variable {p p' : Result (Solution d D K)} {s : Numeric.Service d.capacity V W K}
    {n : ℕ} {h : Curve.Balanced d} {short : d.levels*d.levels ≤ d.side}
    {v : Face d D K} {m m' : Result (List (Numeric.Table d.capacity K))}

def Face.Execution (v : Face d D K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side) (s : Numeric.Service d.capacity V W K)
    (p : Result (Solution d D K)) (m : Result (List (Numeric.Table d.capacity K))) :=
  ∃ u, v.Front h short (v.port h short s) u m ∧
    p = v.finish h short s.buffer s.aperture u

theorem Face.Execution.unique (e : v.Execution h short s p m)
    (e' : v.Execution h short s p' m') : p = p' ∧ m = m' := by
  obtain ⟨_,a,rfl⟩ := e
  obtain ⟨_,b,rfl⟩ := e'
  obtain ⟨j,rfl⟩ := Hardware.Session.unique a b
  cases j
  exact ⟨rfl,rfl⟩

theorem physicalReader_tagged (f : physicalReader.run z y p)
    (ok : s.Valid n) (et : s.buffer = z.table) (el : s.aperture = z.lens)
    (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side) (a : Ready z y)
    (A : Index d → Index d → K) (j : (visible a).Agrees A) :
    ({visible a with diag := A} : Face d D K).Execution h short s
      p (Numeric.rounds s p.value.request) := by
  have e : s.value = z.raw := by
    simp only [Numeric.Service.value,et,el]
    rfl
  obtain ⟨u,b,t,r,i,k,g⟩ := physicalReader_local f ok e h short a A j
  refine ⟨u,r,g.trans ?_⟩
  rw [et,el]
  exact finish_eq h short a u i k

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

