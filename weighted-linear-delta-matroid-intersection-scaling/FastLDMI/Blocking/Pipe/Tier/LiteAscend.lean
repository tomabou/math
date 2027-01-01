import FastLDMI.Blocking.Pipe.Tier.LiteSpawn

/-! Finish a desk call by updating local class colors, entering a second branch, or settling the outstanding loan. -/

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


theorem spawn_cost (w : Zone I X K) (p : I → I) (k : I) (U : Finset I) (f : (Scene I X K)) :
    (spawn w p k U f).cost ≤ 500*(w.H.card+1) := by
  have t := Tag.expand_cost w.plan.row w.H p U
  cases f with
  | root j =>
    have := Tag.group_cost w.H p k
    let u := Tag.union w.H (Tag.group w.H p k).value (Tag.expand w.plan.row w.H p U).value
    have e := Tag.union_cost w.H (Tag.group w.H p k).value (Tag.expand w.plan.row w.H p U).value
    have r := Mini.next_cost j.x j.y k u.value
    simp only [u] at r
    simp only [spawn,spawnFee,localOps,directRow];scalar_charges
  | inner l a =>
    have := footprint_cost w.H w.paid p l k
    let u := Tag.union w.H (footprint w.H w.paid p l k).value (Tag.expand w.plan.row w.H p U).value
    have e := Tag.union_cost w.H (footprint w.H w.paid p l k).value (Tag.expand w.plan.row w.H p U).value
    have r := Mini.second_cost w.paid l k u.value
    simp only [u] at r
    simp only [spawn,spawnFee,localOps,directRow];scalar_charges

def refund (u : Locker q I K) : Option (X × X) → Result (Locker q I K)
  | none => ⟨u,localOps 2 1 0⟩
  | some (a,b) =>
    let v := u.combine a b
    ⟨v.value,localOps 4 1 0+callWith 3+v.cost⟩

theorem refund_ok (h : l₀.Stores M) (r : Option (X × X)) :
    (refund l₀ r).value.Stores (repay M r) := by
  cases r with
  | none => exact h
  | some v => exact h.combine v.1 v.2

theorem refund_cost (u : Locker q I K) (r : Option (X × X)) :
    (refund u r).cost ≤ 600*q.term := by
  have := q.one
  cases r with
  | none => simp only [refund,localOps];scalar_charges
  | some v =>
    have := u.combine_cost v.1 v.2
    simp only [refund,localOps];scalar_charges

def together (H U V : Finset I) (k : I) : Result (Finset I) :=
  ⟨H ∩ insert k (U ∪ V),localOps 4 0 2+callWith 4+
    H.card*(readNode 2+2*fetch1+3*test1+store1+pass1)⟩

theorem together_ok (s : U ⊆ H) (t : V ⊆ H) (v : k ∈ H) :
    (together H U V k).value = insert k (U ∪ V) :=
  inter_eq_right.mpr (insert_subset v (union_subset s t))

theorem together_cost (H U V : Finset I) (k : I) :
    (together H U V k).cost ≤ 40*(H.card+1) := by
  simp only [together,localOps];scalar_charges

def ascend (w : Zone I X K) (u : Locker q I K) (cold : X → Option I) (ps : (List (Option I)))
    (p : I → I) (V : Finset I) : (Trail I X K) → Result (Parcel q I K)
  | .stop =>
    let v := Tag.cover w.plan.row w.H p V
    ⟨⟨.idle v.value,u,cold,ps,[],pause⟩,localOps 10 3 8+callWith 4+v.cost⟩
  | .first f k r h =>
    let v := spawn w p k V f
    let j := Duty.mk p v.value (.second f k r V h)
    ⟨⟨.start j,u,cold,ps,[],pause⟩,localOps 14 3 18+callWith 5+v.cost⟩
  | .second f k r U h =>
    let y := refund u r
    let d := together w.H U V k
    let j := Duty.mk p f h
    ⟨⟨.confirm j d.value,y.value,cold,ps,[],pause⟩,
      localOps 15 3 14+callWith 2+y.cost+callWith 4+d.cost⟩


end Parcel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

