import FastLDMI.Blocking.Pipe.Tier.LiteForecast

/-! For an inner task the right operand keeps the minimum address of its class. This weak property needs no validity assumption on speculative branch outcomes. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable {sl : Lane I K} {r : ContextA I K} {s : Front I X K}
    {w : Zone I X K} {m : ActiveTape X I K} {p : TaskB I X K}
    {f : Face I X K} {h : TrailB I X K} {tk : Chit I X K} {z : Shipment I X K}
    {v : Cursor I X K} {l : Packet I X K}

variable [Fintype I] [Fintype X]

structure Central (T : Finset I) (l : Lane I K) : Prop where
  left : l.l ⊆ T
  right : l.r ⊆ T
  early : Pipe.Minimal l.r l.j

theorem Central.sub (u : Central T sl) : sl.Seats ⊆ T :=
  union_subset u.left u.right

theorem Central.start (g : Scheme T H φ A) (p : k ∈ H) (x y : I → K) :
    Central T (Lane.start T φ x y k) :=
  ⟨empty_subset _,filter_subset _ _,lowest_iff.mp (lower_fiber g (g.later p))⟩

theorem Central.first (g : Scheme T H φ A) (p : k ∈ H) (B : I → I → K)
    (u : Central T sl) : Central T (Lane.first T φ B sl k) := by
  have t := lowest_iff.mp (lower_fiber g (g.later p))
  unfold Lane.first Lane.pair
  split
  · split
    · exact ⟨filter_subset _ _,u.right,u.early⟩
    exact ⟨u.right,filter_subset _ _,t⟩
  exact ⟨empty_subset _,filter_subset _ _,t⟩

theorem Central.next (u : Central T sl) (f : U ⊆ T) (h : k ∈ U) (B : I → I → K) :
    Central T (Lane.second B sl k U) := by
  unfold Lane.second
  split
  · exact ⟨u.left,f,pin_minimal h⟩
  exact ⟨u.right,f,pin_minimal h⟩

theorem Central.first_mem (g : Scheme T H φ A) (p : k ∈ H)
    (sl : Lane I K) (B : I → I → K) : k ∈ (Lane.first T φ B sl k).Seats := by
  have n := self_fiber (φ:=φ) (g.later p)
  unfold Lane.first Lane.pair
  split
  · split
    · exact mem_union_left _ n
    exact mem_union_right _ n
  exact mem_union_right _ n

def Balanced (T : Finset I) : Face I X K → Prop
  | .root _ => True
  | .inner l _ => Central T l

theorem Balanced.child (g : Scheme T H φ A) (p : k ∈ H) (u : Balanced T f)
    (B : I → I → K) (U : Finset I) (c : Machine I X) :
    Balanced T (childB B T c φ k U f) := by
  cases f with
  | root j =>
    refine ⟨empty_subset _,union_subset (Central.start g p ..).sub cluster_sub,?_⟩
    exact pin_minimal (mem_union_left _ (mem_union_right _ (self_fiber (g.later p))))
  | inner l a =>
    have t : Central T l := u
    exact t.next (union_subset (t.first g p B).sub cluster_sub)
      (mem_union_left _ (Central.first_mem g p l B)) B

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

