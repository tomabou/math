import FastLDMI.Blocking.Pipe.Tier.LiteSensor

/-! Entering the front scan. Distinct gates are fused before descending. Short rows are copied only once per fresh packet. -/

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
    {h₀ : ContextA I K} {s₀ : Front I X K} {tk : Chit I X K}
local notation "Pk" => Packet I X K
local notation "Sh" => Shipment I X K
local notation "Fr" => Front I X K

namespace Sensor
variable {z : Registry q} {z₀ : Registry rq} {r₀ : Sensor rq I K}
local notation "Send" => Output I Sh (Sensor q I K)
local notation "SendW" => Output I Sh (Sensor rq I K)

def alert (c : I → I) (t : Chit I X K) : Pulse I Sh :=
  let v := toll c t
  ⟨some (t,v),v,false⟩

def sendTime :=
  2*test1+fields 6+fetch1+3*formNode 2+2*formNode 3+callWith 2+
    formNode 2+produce 1

def notify (o : Arms.Dag.Order I) (H : Finset I) (c : I → I) (z : Registry q)
    (j : Pk) : Result Send :=
  let fee := localOps 8 2 4 + 2*directKey + sendTime
  if z.key j.a = z.key j.b then
    ⟨some (alert c (.item j false),⟨c,z,.idle⟩),fee⟩
  else
    let a := z.combine j.a j.b
    let x := Page.load (entries o H) j.x
    let y := Page.load (entries o H) j.y
    ⟨some (alert c (.item j true),⟨c,a.value,.root x.value.data y.value.data⟩),
      fee+callWith 3+a.cost+2*callWith 2+x.cost+y.cost+
        2*H.card*directRow+localOps 5 0 4⟩

theorem notify_cost (o : Arms.Dag.Order I) (H : Finset I) (c : I → I)
    (z : Registry q) (j : Pk) :
    (notify o H c z j).cost ≤ 512*q.term+256*(H.card+1) := by
  have := (z.combine_ok j.a j.b).2.2
  have x := (Page.load_ok o H j.x).2
  have y := (Page.load_ok o H j.y).2
  simp only [notify,directRow,directKey,localOps,sendTime]
  split <;> scalar_charges

def root (o : Arms.Dag.Order I) (H : Finset I) (c : I → I) (z : Registry q)
    (x y : I → K) : Result Send :=
  let v := rankProbe o H x y
  let fee := callWith 4+v.cost+localOps 6 2 6+sendTime
  match v.value with
  | none => ⟨some (alert c .leaf,⟨c,z,.back (Tag.vacant I) .stop⟩),fee⟩
  | some k =>
    let r := localResidue H x y k
    let a := Mini.enter H c r.value k
    ⟨some (alert c (.fork k),⟨c,z,.look a.value (.root x y k)⟩),
      fee+2*callWith 4+r.cost+a.cost+localOps 4 0 4⟩

theorem root_cost (o : Arms.Dag.Order I) (H : Finset I) (c : I → I)
    (z : Registry q) (x y : I → K) :
    (root o H c z x y).cost ≤ 600*(H.card+1) := by
  have := rankProbe_cost o H x y
  simp only [root,localOps,sendTime]
  split
  · scalar_charges
  next k _ =>
    have := localResidue_cost H x y k
    have := Mini.enter_cost H c (localResidue H x y k).value k
    scalar_charges

end Sensor

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

