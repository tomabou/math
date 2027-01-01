import FastLDMI.Blocking.Pipe.Tier.LiteWalkLaw

/-! Entering the second child needs only the occupied mask of the first child. No field combination is repeated on return. -/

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

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {rq : Room w.plan.slot} {σ : X → X} {l : Packet I X K} {sl : Lane I K}
    {f₀ : Face I X K} {ctx : TrailB I X K} {h₀ : Hook I X K}
    {M M₁ : ActiveTape X I K} {s₀ : TaskB I X K} {src dst : Cursor I X K}
    {p₀ : Physical I X K} {msg : Mail X I K} {tk : Chit I X K}
    {cell : Shipment I X K} {cold : X → Option I} {ps : List (Option I)}
    {μ : List X} {j₀ : Pulse I (Mail X I K)}

variable {l₀ : Locker q I K} {l₁ : Locker rq I K}
    {slot : Station rq I K} {tag₀ : Option X} {sk : Bool} {loan : Option (X × X)}
    {b₀ : Stage w rq} {t₀ : Duty I X K} {gear : Gear I X K}

namespace Parcel


def footprint (H : Finset I) (A : I → I → K) (p : I → I) (l : Mini I K)
    (k : I) : Result (Tag I) :=
  let x := Tag.group H p k
  if A l.j k = 0 then
    let v := Tag.union H x.value l.right
    ⟨v.value,2*callWith 3+x.cost+v.cost+directRow+localOps 7 2 0⟩
  else ⟨x.value,callWith 3+x.cost+directRow+localOps 7 2 0⟩

theorem footprint_ok (g : Scheme T H φ A) (n : k ∈ H) (B : I → I → K) (l : Lane I K) :
    (footprint H B (view H φ) (Mini.store H id l) k).value =
      Tag.project H (Lane.first T φ B l k).Seats := by
  simp only [footprint,Mini.store,Tag.group_ok g n,Lane.first,Lane.pair]
  split
  · split
    · exact Tag.union_ok ..
    simp only [Lane.Seats,Tag.union_ok,union_comm]
  simp [Lane.Seats]

theorem footprint_cost (H : Finset I) (B : I → I → K) (p : I → I) (l : Mini I K)
    (k : I) : (footprint H B p l k).cost ≤ 128*(H.card+1) := by
  have := Tag.group_cost H p k
  have := Tag.union_cost H (Tag.group H p k).value l.right
  simp only [footprint,directRow,localOps]
  split <;> scalar_charges

def spawnFee := 2*callWith 4+callWith 3+callWith 5+localOps 16 4 8+directRow

def spawn (w : Zone I X K) (p : I → I) (k : I) (U : Finset I) : (Scene I X K) → Result (Scene I X K)
  | .root j =>
    let g := Tag.group w.H p k
    let v := Tag.expand w.plan.row w.H p U
    let t := Tag.union w.H g.value v.value
    let r := Mini.next j.x j.y k t.value
    let a := if j.y k = 0 then j.a else j.b
    ⟨.inner r.value a,spawnFee+g.cost+v.cost+t.cost+r.cost⟩
  | .inner l a =>
    let g := footprint w.H w.paid p l k
    let v := Tag.expand w.plan.row w.H p U
    let t := Tag.union w.H g.value v.value
    let r := Mini.second w.paid l k t.value
    let b := if w.paid l.j k = 0 then a else w.plan.ord l.j
    ⟨.inner r.value b,spawnFee+g.cost+v.cost+t.cost+r.cost⟩

theorem spawn_ok (g : Scheme w.T w.H φ w.matrix) (n : k ∈ w.H) (e : U ⊆ w.H)
    (f : (Face I X K)) :
    (spawn w (view w.H φ) k U (Scene.pack w.H f)).value =
      Scene.pack w.H (childB w.paid w.T w.plan φ k U f) := by
  cases f with
  | root j =>
    simp only [Scene.pack,spawn,childB,Lane.start_seats,Tag.group_ok g n,
      Tag.expand_ok _ g e,Tag.union_ok]
    rw [←Mini.next_ok w.H id (y:=j.y) (k:=k) rfl]
    rfl
  | inner l a =>
    have b : (Mini.store w.H id l).j = l.j := rfl
    simp only [Scene.pack,spawn,childB,footprint_ok g n,Tag.expand_ok _ g e,Tag.union_ok,
      Mini.second_ok w.H id w.paid (fun _ => rfl),b]


end Parcel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

