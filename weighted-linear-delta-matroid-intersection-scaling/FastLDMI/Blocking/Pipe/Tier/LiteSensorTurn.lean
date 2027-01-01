import FastLDMI.Blocking.Pipe.Tier.LiteSensorDoor

/-! Descend and unwind the compressed front stack. All matrix accesses in these operations use the diagonal page. -/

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

def look (w : Zone I X K) (c : I → I) (z : Registry q)
    (l : Mini I K) (h : Coils I K) : Result Send :=
  let x := localClear w.H l
  let y := w.diag l.j
  let v := rankProbe w.plan.row w.H x.value y
  let fee := callWith 2+x.cost+callWith 4+v.cost+localOps 9 3 5+sendTime
  match v.value with
  | none =>
    let u := l.seats w.H
    ⟨some (alert c .leaf,⟨c,z,.back u.value h⟩),fee+callWith 2+u.cost⟩
  | some k =>
    let r := localBlend w.H y x.value k
    let a := Mini.first w.H w.diag c l k r.value
    ⟨some (alert c (.fork k),⟨c,z,.look a.value (.left l k h)⟩),
      fee+callWith 4+r.cost+callWith 6+a.cost+localOps 4 0 4⟩

theorem look_cost (w : Zone I X K) (c : I → I) (z : Registry q)
    (l : Mini I K) (h : Coils I K) :
    (look w c z l h).cost ≤ 640*(w.H.card+1) := by
  have t := localClear_cost w.H l
  have b := rankProbe_cost w.plan.row w.H (localClear w.H l).value (w.diag l.j)
  simp only [look,localOps,sendTime]
  split
  · have := Mini.seats_cost w.H l;scalar_charges
  next k _ =>
    have := localBlend_cost w.H (w.diag l.j) (localClear w.H l).value k
    have := Mini.first_cost w.H w.diag c l k
      (localBlend w.H (w.diag l.j) (localClear w.H l).value k).value
    scalar_charges

def back (w : Zone I X K) (c : I → I) (z : Registry q) (a : Tag I) :
    Coils I K → Result Send
  | .stop =>
    let x := Tag.update w.H c a
    ⟨some (pause,⟨x.value,z,.idle⟩),sendTime+localOps 5 4 3+callWith 3+x.cost⟩
  | .root x y k =>
    let l := Mini.next x y k a
    ⟨some (pause,⟨c,z,.look l.value .stop⟩),sendTime+localOps 8 4 6+callWith 4+l.cost⟩
  | .left l k h =>
    let v := Mini.second w.diag l k a
    ⟨some (pause,⟨c,z,.look v.value (.right l h)⟩),sendTime+localOps 8 4 8+callWith 4+v.cost⟩
  | .right l h =>
    let u := l.seats w.H
    let v := Tag.union w.H u.value a
    ⟨some (pause,⟨c,z,.back v.value h⟩),
      sendTime+localOps 8 4 5+callWith 2+u.cost+callWith 3+v.cost⟩

theorem back_cost (w : Zone I X K) (c : I → I) (z : Registry q)
    (a : Tag I) (h : Coils I K) :
    (back w c z a h).cost ≤ 240*(w.H.card+1) := by
  cases h <;> simp only [back,localOps,sendTime]
  · have := Tag.update_cost w.H c a;scalar_charges
  next x y k => have := Mini.next_cost x y k a;scalar_charges
  next l k h => have := Mini.second_cost w.diag l k a;scalar_charges
  next l h =>
    have := Mini.seats_cost w.H l
    have := Tag.union_cost w.H (l.seats w.H).value a
    scalar_charges

end Sensor

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

