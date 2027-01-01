import FastLDMI.Blocking.Pipe.Tier.LiteForkRoot

/-! A side fork touches the masked page before reading the pivot. If there is no cross entry, return the stay data without installing a fresh row. -/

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


def sideOps :=
  localOps 36 10 10+4*directRow+7*formNode 5+push1+4*callWith 6+store1

def sideFork (b : Stage w rq) (u : Locker rq I K) (cold : X → Option I)
    (p : I → I) (l : Mini I K) (a : X) (tr : (Trail I X K)) (k : I) : Result (Parcel rq I K) :=
  let x := b.wipe l.right.bits l.x
  let y := w.paid l.j
  let r := b.residual x.value y k
  let mark := spend (I:=I) (X:=X) w.flag (Stage.fee x.value y k)
  let v := Mini.first w.H w.paid p l k r.value
  let cost := sideOps + x.cost + r.cost + v.cost
  if y k = 0 then
    let g := if l.j ≤ p k then w.plan.ord (p k) else w.plan.ord l.j
    let t := Duty.mk p (.inner v.value g) (.first (.inner l a) k none tr)
    let m := ForkData.mk k (.stay (decide (l.j ≤ p k))) none r.value
    ⟨⟨.start t,u,cold,[],[.split m],mark⟩,cost⟩
  else
    let e := u.spare.headD a
    let z := u.place e u.spare.tail r.value false
    let t := Duty.mk p (.inner v.value e) (.first (.inner l a) k (some (e,a)) tr)
    let m := ForkData.mk k .mix (some (e,a)) r.value
    ⟨⟨.start t,z.value,warm cold e,[],[.split m],mark⟩,cost+z.cost⟩

theorem sideFork_cost (b : Stage w rq) (u : Locker rq I K) (cold : X → Option I)
    (p : I → I) (l : Mini I K) (a : X) (tr : (Trail I X K)) (k : I) :
    Fast (sideFork b u cold p l a tr k) := by
  let x := b.wipe l.right.bits l.x
  let y := w.paid l.j
  let r := b.residual x.value y k
  have t := b.wipe_cost l.right.bits l.x
  have i := b.residual_cost x.value y k
  have j := Mini.first_cost w.H w.paid p l k r.value
  have m := u.place_cost (u.spare.headD a) u.spare.tail r.value false
  have s := b.small
  simp only [r,x,y] at i j m
  simp only [Fast,sideFork,sideOps,directRow,localOps]
  split <;> scalar_charges

theorem screen_ok (b : Stage w rq) (h : sl.r ⊆ w.H) :
    (b.wipe (Mini.store w.H id sl).right.bits (Mini.store w.H id sl).x).value =
      sl.screen := by
  simp only [Mini.store,Tag.project,inter_eq_right.mpr h,id_eq,b.wipe_ok h,Lane.screen]

theorem later_ok (n : y k ≠ 0) (x : I → K) :
    Lane.residue x y k = later y x k := by
  simp [Lane.residue,Lane.pivoting,Lane.waiting,n]


end Parcel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

