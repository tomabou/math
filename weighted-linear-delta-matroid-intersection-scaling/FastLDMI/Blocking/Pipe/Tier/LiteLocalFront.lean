import FastLDMI.Blocking.Pipe.Tier.LiteDiagonalSession

/-! The compressed search may use any diagonal view agreeing on ordinary rows in one band. Nothing is required of stale or missing entries outside these tiles. -/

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

def Face.Agrees (v : Face d D K) (A : Index d → Index d → K) :=
  ∀ i ∈ v.ordinary, ∀ j ∈ v.ordinary,
    Scalar.bandOf d.side i = Scalar.bandOf d.side j → A i j = v.diag i j

theorem Face.front_local (v : Face d D K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side)
    (p : Lite.Hardware.Backend (Index d) K (Ticket D d.capacity))
    (u : Answer d D K) (b : Result (List p.port.Table))
    (A : Index d → Index d → K) (j : v.Agrees A) :
    ({ v with diag := A } : Face d D K).Front h short p u b ↔ v.Front h short p u b := by
  have e : ∀ H ∈ Bank.rows v.ordinary d.side d.levels, block H A = block H v.diag := by
    intro H m
    funext i k
    simp only [block]
    split
    next l =>
      obtain ⟨a,b,x⟩ := Scalar.band_rows m l.1 l.2
      exact j _ a _ b x
    rfl
  exact session_tiles v.kit.value.names (v.pilot h short) p (Fuel.store d.capacity)
    d.trail v.labels u b e

theorem physicalReader_local {p : Result (Solution d D K)}
    {s : Numeric.Service d.capacity V W K} {n : ℕ}
    (f : physicalReader.run z y p) (ok : s.Valid n) (e : s.value = z.raw)
    (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side) (a : Ready z y)
    (A : Index d → Index d → K) (j : (visible a).Agrees A) :
    ∃ u b t, ({visible a with diag := A} : Face d D K).Front h short
      ((visible a).port h short s) u (Numeric.rounds s p.value.request) ∧
      directBuilder.run z y u.value.2 b ∧ decoder.run z y b.value t ∧
      p = physicalValue z y u b t := by
  obtain ⟨_,_,_,x,i,l,r⟩ := physicalReader_visible f ok e h short a
  exact ⟨_,_,_,((visible a).front_local h short _ _ _ A j).mpr x,i,l,r⟩

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

