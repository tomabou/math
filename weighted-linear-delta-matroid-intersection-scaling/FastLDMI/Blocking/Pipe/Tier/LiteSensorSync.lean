import FastLDMI.Blocking.Pipe.Tier.LiteSensorScan

/-! Every transition of the front driver is reproduced with the two local tag components and page data. -/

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

theorem back_ok (g : Scheme w.T w.H φ w.matrix)
    (a : Full w.T φ U) (v : Memory w.T w.H φ h₀)
    (z : Registry rq) : ViewStep w rq z (.back φ z.key U h₀) := by
  cases h₀ with
  | stop =>
    rw [ViewStep,front,cart,inspect,Step]
    refine ⟨encode w.H z (.idle (repaint U φ) z.key),
      ?_,coupled (w:=w) (g.merge a) rfl⟩
    simp only [pause,Option.map_none,device,encode,process,enclose,back,Tag.update_ok]
  | root x y k =>
    have n : k ∈ w.H := v
    rw [ViewStep,front,cart,inspect,Step]
    refine ⟨encode w.H z (.look φ z.key (Lane.follow U x y k) .stop),
      ?_,coupled (w:=w) ⟨g,⟨.empty,a⟩,trivial⟩ rfl⟩
    simp only [pause,Option.map_none,device,encode,process,enclose,back,Mini.next_ok w.H (slice w.H) (hit n y)]
  | left l k h =>
    obtain ⟨_,b,r⟩ := v
    rw [ViewStep,front,cart,inspect,Step]
    refine ⟨encode w.H z (.look φ z.key (Lane.second w.diag l k U) (.right l h)),
      ?_,coupled (w:=w) ⟨g,b.second a ..,b,r⟩ rfl⟩
    simp only [pause,Option.map_none,device,encode,process,enclose,back,Mini.second_ok w.H (slice w.H) w.diag (square w)]
  | right l h =>
    obtain ⟨b,r⟩ := v
    rw [ViewStep,front,cart,inspect,Step]
    refine ⟨encode w.H z (.back φ z.key (l.Seats ∪ U) h),
      ?_,coupled (w:=w) ⟨g,b.seats.union a,r⟩ rfl⟩
    simp only [pause,Option.map_none,device,encode,process,enclose,back,Mini.seats_ok,Tag.union_ok]

theorem emulates (w : Zone I X K) (q : Room w.plan.slot) :
    Sim (front w) (device w q).driver id (protect w.H) (Coupled w q) := by
  refine partner (local_front w) (fun _ h => protect_ok h) ?_
  rintro s u ⟨v,z,e,rfl⟩
  refine ⟨v,?_⟩
  cases s <;> simp only [key] at e <;> subst_vars
  · refine ⟨rfl,?_⟩
    intro x
    exact ⟨v,z,rfl,rfl⟩
  · exact notify_ok v z _
  · exact root_ok v z _ _
  · exact look_ok v.1 v.2.1 v.2.2 z
  · exact back_ok v.1 v.2.1 v.2.2 z

end Sensor

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

