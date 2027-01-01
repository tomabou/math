import FastLDMI.Blocking.Pipe.Tier.LiteForkLaw

/-! An empty screened lane stops at once. Orientation of a surviving pair uses a local slab scan. -/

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


def orient (c : Machine I X) (u : Locker q I K) (p : (Duty I X K)) (cold : X → Option I)
    (a b : X) (m : (Stroke I X K)) : Result (Parcel q I K) :=
  let t := lastPair c.row c.H (u.val a) (u.val a)
  let r := if t.value = none then Gear.flat p b a else Gear.flat p a b
  ⟨⟨r,u,cold,[],[m],pause⟩,callWith 4+t.cost+localOps 12 3 14+push1⟩

theorem orient_ok (h : l₀.Stores M) (c : Machine I X) (p : (TaskB I X K))
    (cold : X → Option I) (a b : X) (m : (Stroke I X K)) :
    Same c.H (orient c l₀ (Duty.pack c.H p) cold a b m).value
      (orientB c p M a b) (cold,[]) [m] := by
  have e : (lastPair c.row c.H (M.book.val a) (M.book.val a)).value =
      spot c.row c.H (M.book.val a) := lastPair_ok ..
  simp only [orient,orientB,h.val,e]
  split <;> exact ⟨rfl,h,rfl,rfl,rfl⟩

theorem orient_pulse (c : Machine I X) (u : Locker q I K) (p : (Duty I X K)) (cold : X → Option I)
    (a b : X) (m : (Stroke I X K)) :
    (orient c u p cold a b m).value.pulse = pause := rfl

theorem orient_cost (c : Machine I X) (u : Locker q I K) (p : (Duty I X K))
    (cold : X → Option I) (a b : X) (m : (Stroke I X K)) :
    (orient c u p cold a b m).cost ≤ 180*(c.H.card+1) := by
  have := lastPair_cost c.row c.H (u.val a) (u.val a)
  simp only [orient,localOps];scalar_charges

def low (b : Stage w rq) (u : Locker rq I K) (p : (Duty I X K))
    (cold : X → Option I) (l : Mini I K) (a : X) : Result (Parcel rq I K) :=
  let x := b.wipe l.right.bits l.x
  let y := b.support x.value
  let t := callWith 3+callWith 2+x.cost+y.cost+localOps 18 6 12+push1
  if y.value = false then
    ⟨⟨.confirm p ∅,u,cold,[],[.empty],pause⟩,t⟩
  else
    let e := u.spare.headD a
    let z := u.place e u.spare.tail x.value false
    let v := orient w.plan z.value p (warm cold e) e (w.plan.ord l.j)
      (.wipe (some (e,x.value)))
    ⟨v.value,t+callWith 5+z.cost+store1+formNode 4+callWith 7+v.cost⟩

def bottom (b : Stage w rq) (u : Locker rq I K) (p : (Duty I X K))
    (cold : X → Option I) : Result (Parcel rq I K) :=
  match p.scene with
  | .root j => orient w.plan u p cold j.a j.b (.wipe none)
  | .inner l a => low b u p cold l a


end Parcel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

