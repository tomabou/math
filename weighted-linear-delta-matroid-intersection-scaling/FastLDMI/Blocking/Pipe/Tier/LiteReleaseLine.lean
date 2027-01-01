import FastLDMI.Blocking.Pipe.Tier.LitePaymentLine

/-! Deferred left and right handles carry precise ownership. In particular an address newly requested by the desk is not needed by a sibling step in the same burst. -/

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

def owed (w : Zone I X K) : Cable I (Mail X I K) where
  Wire := Dispatch X I K
  rel C m u := ∃ a b, u = ⟨Station.cover a b m,a,b⟩ ∧ Terms w C m a b
  grow := by
    rintro C E m u h ⟨a,b,rfl,x,y⟩
    exact ⟨a,b,rfl,x.more h,y.more h⟩

def arrivedLeft (w : Zone I X K) : Cable I (Mail X I K) where
  Wire := Dispatch X I K
  rel C m u := ∃ a b, u = ⟨Station.cover a b m,a,b⟩ ∧
    (∀ i, a = some i → i ∈ C ∧ m.x = w.matrix i) ∧
    Due w.matrix C (postB w.plan w.T m) b m.y
  grow := by
    rintro C E m u h ⟨a,b,rfl,x,y⟩
    exact ⟨a,b,rfl,fun i r => ⟨h (x i r).1,(x i r).2⟩,y.more h⟩

theorem pay_due {s t : Option I} {x : I → K} (h : Due A C s t x) (e : C ⊆ E)
    (i : I) (l : t = some i) :
    i ∈ expand E s ∧ x = A i := by
  obtain ⟨k,v⟩ := h _ l
  exact ⟨k.elim (fun j => expand_self (e j)) (from_register E s i),v⟩

def postOne (w : Zone I X K) : Chip I K (owed w) (arrivedLeft w) :=
  feeder _ _ (fun x => postA w.plan w.T x.raw) id

def post_one_ok (s : Domain I) (w : Zone I X K) (q : Room d) :
    Realizes s w.matrix (postLeft w q) (postOne w) :=
  feeder_ok s w.matrix q (owed w) (arrivedLeft w) _ (fun x => postA w.plan w.T x.raw) id (by
    rintro C E m _ h ⟨a,b,rfl,x,y⟩
    exact ⟨rfl,a,b,rfl,pay_due x h,y.more (h.trans expand_self)⟩)

def DueRight (w : Zone I X K) (C : Finset I) (m : (Mail X I K)) (a : Envelope X I K) :=
  Due w.matrix C (postB w.plan w.T m) a.key m.y ∧ a = carrying m a.key


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

