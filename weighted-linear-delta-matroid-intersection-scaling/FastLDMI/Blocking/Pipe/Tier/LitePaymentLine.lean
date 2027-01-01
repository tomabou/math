import FastLDMI.Blocking.Pipe.Tier.LiteFeeder

/-! The two incoming prefetchers issue the remaining parts of the desk grant. They carry all prior reservations forward. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
open Flow
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {A : I → I → K} {d : Arms.Dag.Order X}
    {w : Zone I X K} {rq : Room w.plan.slot} {q : Room d}
    {C E : Finset I} {D : Type}
namespace Hardware

open Station

def frontOne (w : Zone I X K) :
    Chip I K (initial I X K) (half w) :=
  feeder _ _ (preA w.plan w.T) id

def frontTwo (w : Zone I X K) :
    Chip I K (half w) (clear w) :=
  feeder _ _ (preB w.plan w.T) id

def first_ok (s : Domain I) (w : Zone I X K) (q : Room d) :
    Realizes s w.matrix (preLeft w q) (frontOne w) :=
  feeder_ok s w.matrix q (initial I X K) (half w) _ (preA w.plan w.T) id (by
    rintro C E x _ h ⟨rfl,p⟩
    exact ⟨rfl,rfl,p.more (h.trans expand_self),from_register _ _⟩)

def second_ok (s : Domain I) (w : Zone I X K) (q : Room d) :
    Realizes s w.matrix (preRight w q) (frontTwo w) :=
  feeder_ok s w.matrix q (half w) (clear w) _ (preB w.plan w.T) id (by
    rintro C E x _ h ⟨rfl,p,o⟩
    exact ⟨rfl,rfl,p.more (h.trans expand_self),o.more (h.trans expand_self),from_register _ _⟩)


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

