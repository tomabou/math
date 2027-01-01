import FastLDMI.Blocking.Pipe.Tier.LiteSensorOpen

/-! Agreement of local page reads suffices for each diagonal pivot, including both alternative lane layouts. -/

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

theorem diagonalBlend (w : Zone I X K) (m : k ∈ w.H) (i : I) (x : I → K) :
    (localBlend w.H (w.diag i) (slice w.H x) k).value =
      slice w.H (later (w.diag i) x k) := by
  have t := localBlend_ok m (w.diag i) x
  rwa [square] at t

theorem look_ok (g : Scheme w.T w.H φ w.matrix)
    (a : Paint w.T φ sl) (v : Memory w.T w.H φ h₀)
    (z : Registry rq) : ViewStep w rq z (.look φ z.key sl h₀) := by
  have p := (clipped w.H sl.screen).probe (o:=w.plan.row) (Agrees.refl _ (w.diag sl.j))
  rw [ViewStep,front,cart,inspect]
  cases e : probe w.plan.row w.plan.H sl.screen (w.diag sl.j) with
  | none =>
    rw [Step]
    refine ⟨encode w.H z (.back φ z.key sl.Seats h₀),
      ?_,coupled (w:=w) ⟨g,a.seats,v⟩ rfl⟩
    have l : (Mini.store w.H (slice w.H) sl).j = sl.j := rfl
    simp only [device,encode,process,look,rankProbe_ok,localClear_ok,l,p,
      show probe w.plan.row w.H sl.screen _ = _ from e,Mini.seats_ok]
    rfl
  | some k =>
    rw [Step]
    have n : k ∈ w.H := probe_here e
    refine ⟨encode w.H z (.look φ z.key (Lane.first w.T φ w.diag sl k) (.left sl k h₀)),
      ?_,coupled (w:=w) ⟨g,a.first ..,n,a,v⟩ rfl⟩
    have l : (Mini.store w.H (slice w.H) sl).j = sl.j := rfl
    have j := Mini.first_ok (sl:=sl) g n (slice w.H) w.diag (square w)
      (fun _ => diagonalBlend w n sl.j sl.screen)
    simp only [device,encode,process,look,rankProbe_ok,localClear_ok,l,p,
      show probe w.plan.row w.H sl.screen _ = _ from e,j,enclose,alert,toll,visible n,ink]
    rfl

end Sensor

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

