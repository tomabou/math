import FastLDMI.Blocking.Pipe.Tier.LiteAcquisition

/-! Compose the charged search with the mask compiler and color pass. The latter may rename colors while preserving the partition and the exact selected vectors. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

def returnValue (z : BandInput d V W D K) (y : Prepared d D K) (u : Answer d D K)
    (b : Result (Plot d D K)) (e : Result (Display d D K)) :
    Result (Solution d D K) :=
  ⟨⟨u.value.1,e.value.choice,e.value.color⟩,frontTime z y u+b.cost+e.cost+200⟩

def Read (c : Builder) (r : Decoder)
    (z : BandInput d V W D K) (y : Prepared d D K) (p : Result (Solution d D K)) :=
  ∃ u b e, Perform z y u ∧ c.run z y u.value.2 b ∧ r.run z y b.value e ∧
    p = returnValue z y u b e

def service (c : Builder) (r : Decoder) : Reader where
  run := Read c r

theorem supply {c : Builder} {r : Decoder} (s : Builds c) (t : Restores r) :
    Available (service c r) := by
  constructor
  · intro d V W D K _ _ z y u v a f
    obtain ⟨p,b,e,x,j,k,rfl⟩ := a
    obtain ⟨g,m,b',l,w,i,rfl⟩ := f
    cases x.unique l
    cases s.unique j w
    cases t.unique k i
    rfl
  intro d V W D K _ _ z y h short a
  obtain ⟨u,out,f,p⟩ := acquire h short a
  obtain ⟨b,l,g,m,k⟩ := s.complete h short a p.solved p.strip
  obtain ⟨e,i,q,x,j⟩ := t.complete h short a p.solved g
  refine ⟨_,⟨_,_,_,f,l,i,rfl⟩,revised z y.live out e.value.color,
    q,p.ordered,x,rfl,p.calls,p.fresh,p.ledger,?_⟩
  exact combined h p.time m k j

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

