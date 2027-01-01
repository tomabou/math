import FastLDMI.Blocking.Pipe.Tier.LiteOrientLaw

/-! On a flat scan compute the scalar once. The new row pointer is shared by the ledger and replay. A zero scalar still performs the specified class union. -/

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


def install (u : Locker q I K) (e a : X) (x : I → K) (t : K) : Result (Locker q I K) :=
  let y := u.place e u.spare.tail x true
  if t = 0 then
    let z := y.value.combine e a
    ⟨z.value,callWith 5+y.cost+test1+callWith 3+z.cost+localOps 6 0 0⟩
  else ⟨y.value,callWith 5+y.cost+localOps 6 1 0⟩

theorem install_ok (h : l₀.Stores M) (c : Machine I X) (a b e : X) :
    (install l₀ e b (c.delta M a b) (slope c.row c.H (M.book.val a) (M.book.val b))).value.Stores
      (c.load M a b e M.spare.tail) := by
  simp only [install,Machine.load,h.spare]
  split
  · exact (h.place _ _ _ true).combine _ _
  exact h.place _ _ _ true

theorem install_cost (u : Locker q I K) (e a : X) (x : I → K) (t : K) :
    (install u e a x t).cost ≤ 1200*q.term := by
  have := q.one
  have := u.place_cost e u.spare.tail x true
  have := (u.place e u.spare.tail x true).value.combine_cost e a
  simp only [install,localOps]
  split <;> scalar_charges

def flatOps :=
  localOps 23 5 10+3*formNode 5+3*push1+formNode 8+store1+2*callWith 3+callWith 5

def flat (l : Stage w rq) (u : Locker rq I K) (p : (Duty I X K))
    (cold : X → Option I) (a b : X) : Result (Parcel rq I K) :=
  let d := l.delta (u.val a) (u.val b)
  let v := l.support d.value.2
  let z := spend (I:=I) (X:=X) w.flag d.value.1
  let cost := flatOps + d.cost+v.cost
  if v.value = false then
    let k := u.combine a b
    ⟨⟨.confirm p ∅,k.value,cold,[],[.flat a b none],z⟩,cost+k.cost⟩
  else
    let e := u.spare.headD a
    let k := install u e b d.value.2 d.value.1
    let t := Gear.walk p false e none (k.value.val a) (.tie a e (.tie a b .stop))
    let f := warm cold e
    let m := Stroke.flat a b (some (e,d.value.2,decide (d.value.1 = 0)))
    ⟨⟨t,k.value,f,[f a],[m],z⟩,cost+k.cost⟩

theorem flat_cost (l : Stage w rq) (u : Locker rq I K) (p : (Duty I X K))
    (cold : X → Option I) (a b : X) : Fast (flat l u p cold a b) := by
  let d := l.delta (u.val a) (u.val b)
  have a₁ := l.delta_cost (u.val a) (u.val b)
  have a₂ := l.support_cost d.value.2
  have a₃ := u.combine_cost a b
  have a₄ := install_cost u (u.spare.headD a) b d.value.2 d.value.1
  have := rq.one
  simp only [d] at a₂ a₄
  simp only [Fast,flat,flatOps,localOps]
  split <;> scalar_charges


end Parcel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

