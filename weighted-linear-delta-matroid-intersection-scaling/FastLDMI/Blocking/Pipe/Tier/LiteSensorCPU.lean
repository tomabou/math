import FastLDMI.Blocking.Pipe.Tier.LiteSensorTurn

/-! Deploy the front actions as a weighted device. Even a speculative poll is bounded by the short-row allowance. -/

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

def process (w : Zone I X K) (c : I → I) (z : Registry q) : Cue I X K → Result Send
  | .idle => ⟨none,produce 1⟩
  | .notify j => notify w.plan.row w.H c z j
  | .root x y => root w.plan.row w.H c z x y
  | .look l h => look w c z l h
  | .back a h => back w c z a h

def device (w : Zone I X K) (rq : Room w.plan.slot) :
    Device I Pk Sh (Sensor rq I K) where
  poll u :=
    let r := process w u.color u.gate u.task
    ⟨r.value,localOps 8 5 2+callWith 5+r.cost⟩
  input u j := ⟨{u with task := .notify j},localOps 4 0 6⟩

theorem rated (b : Stage w rq) :
    Device.Rated rq.interval rq.term (device w rq) := by
  have q := rq.one
  have t := b.small
  constructor
  · rintro ⟨c,z,u⟩
    refine le_trans ?_ (Device.lower ..)
    cases u <;> simp only [device,process,localOps]
    · scalar_charges
    next j => have := notify_cost w.plan.row w.H c z j;scalar_charges
    next x y => have := root_cost w.plan.row w.H c z x y;scalar_charges
    next l h => have := look_cost w c z l h;scalar_charges
    next a h => have := back_cost w c z a h;scalar_charges
  intro s x
  simp only [device,localOps]
  scalar_charges

theorem alert_eq (φ : I → I) (H : Finset I) (t : Chit I X K) (v : Local H t) :
    alert (view H φ) t =
      ⟨(ink (toll φ) t).message.map (fun x => (x,(ink (toll φ) t).column)),
        (ink (toll φ) t).column,false⟩ := by
  cases t with
  | item | leaf => rfl
  | fork k =>
    have m : k ∈ H := v
    simp [alert,ink,toll,visible m]

theorem coupled (v : Accurate w.T w.H w.matrix s₀)
    (e : z₀.key = key s₀) : Coupled w rq s₀ (encode w.H z₀ s₀) :=
  ⟨v,z₀,e,rfl⟩

end Sensor

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

