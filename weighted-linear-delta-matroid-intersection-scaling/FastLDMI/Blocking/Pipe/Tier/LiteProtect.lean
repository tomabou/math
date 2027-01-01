import FastLDMI.Blocking.Pipe.Tier.LiteTrackScript

/-! Passing projected fork tags through the two column relays preserves the address stream. -/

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
variable {rq : Room w.plan.slot} {limit W depth L₀ W₀ : ℕ}
    {σ : ℕ → X} {z : Layout I q} {μ : List X} {hs : List (Finset I)}
    {bill : Spool.Bill I} {xs : List P} {ys : List Q} {win : Bool}
    {ln : Memo.Link X I K} {cap : ℕ} {bids : List (Bid D I K)}

namespace Station
variable {g₀ : Pilot w rq hs} {u₀ : TrackList w rq L hs}
   {lower : Assembly I (Mail X I K)}

theorem prefetch_sim (h : P → Option I) {f : P → P} (u : ∀ z, h (f z) = h z) :
    Sim (prefetch h) (prefetch h) f f (fun s t => s = t.map f) where
  need := by
    rintro _ (_|y) f rfl a
    · cases a
      exact ⟨_,rfl,fun _ => rfl⟩
    contradiction
  give := by
    rintro _ (_|y) e t rfl a
    · contradiction
    cases a
    refine ⟨_,_,rfl,?_,rfl⟩
    simp [ink,relayPulse,u]

theorem passA (w : Zone I X K) :
    Sim (prefetch (preA (K:=K) w.plan w.T)) (prefetch (preA w.plan w.T))
      (protect w.H) (protect w.H) (fun s t => s = t.map (protect w.H)) := by
  refine prefetch_sim _ ?_
  rintro ⟨z,i⟩;cases z with
  | fork => simp only [protect]; split <;> rfl
  | _ => rfl

theorem passB (w : Zone I X K) :
    Sim (prefetch (preB (K:=K) w.plan w.T)) (prefetch (preB w.plan w.T))
      (protect w.H) (protect w.H) (fun s t => s = t.map (protect w.H)) := by
  refine prefetch_sim _ ?_
  rintro ⟨z,i⟩;cases z with
  | fork => simp only [protect]; split <;> rfl
  | _ => rfl

theorem launch_ok (b : Stage w rq) (s : Scheme w.T w.H w.plan.base w.matrix)
    {l₀ l₁ : Assembly I (Mail X I K)} (k : Scalar.Fits id l₀ l₁) :
    Scalar.Fits id (segment w μ l₀) (launch b μ l₁) := by
  have a := (k.common (handOver w) none).common (atLeft w) none
  have t := a.mountSim (emulates b) (start_ok s rq μ)
  have h := t.mountSim (passB w) (show (none : Option (Shipment I X K)) = none.map (protect w.H) from rfl)
  have u := h.mountSim (passA w) (show (none : Option (Shipment I X K)) = none.map (protect w.H) from rfl)
  have r := u.mountSim (Sensor.emulates w rq) (Sensor.initial s rq)
  exact r.common _ none

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

