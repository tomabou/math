import FastLDMI.Blocking.Pipe.Tier.LiteCluster

/-! Local interface conditions for a streaming implementation. Both suspension and speculative prefixes must preserve these conditions. -/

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

variable {sl : Lane I K} {r : ContextA I K} {s : Front I X K}
    {w : Zone I X K} {m : ActiveTape X I K} {p : TaskB I X K}
    {f : Face I X K} {h : TrailB I X K} {tk : Chit I X K} {z : Shipment I X K}
    {v : Cursor I X K} {l : Packet I X K}

structure Causal {I P Q R : Type} (p : Driver I P Q R) (accept : P → Prop)
    (offer : Q → Prop) (safe : R → Prop) : Prop where
  take : ∀ s f, safe s → p s = .need f → ∀ x, accept x → safe (f x)
  send : ∀ s e t, safe s → p s = .give e t →
    safe t ∧ ∀ y ∈ e.message, offer y

def Any {P : Type} (_ : P) := True

def Local (H : Finset I) : Chit I X K → Prop
  | .fork k => k ∈ H
  | _ => True

def Ticket (H : Finset I) (z : Shipment I X K) := Local H z.1

def Paint (T : Finset I) (φ : I → I) (sl : Lane I K) :=
  Full T φ sl.l ∧ Full T φ sl.r

theorem Paint.seats (g : Paint T φ sl) : Full T φ sl.Seats :=
  g.1.union g.2

theorem Paint.start (T : Finset I) (φ : I → I) (x y : I → K) (k : I) :
    Paint T φ (Lane.start T φ x y k) := ⟨.empty,fiber_full ..⟩

theorem Paint.first (g : Paint T φ sl) (A : I → I → K) (k : I) :
    Paint T φ (Lane.first T φ A sl k) := by
  unfold Lane.first Lane.pair
  split
  · split
    · exact ⟨fiber_full ..,g.2⟩
    exact ⟨g.2,fiber_full ..⟩
  exact ⟨.empty,fiber_full ..⟩

theorem Paint.second (g : Paint T φ sl) (e : Full T φ U) (A : I → I → K) (k : I) :
    Paint T φ (Lane.second A sl k U) := by
  unfold Lane.second
  split
  · exact ⟨g.1,e⟩
  exact ⟨g.2,e⟩

def Memory (T H : Finset I) (φ : I → I) : ContextA I K → Prop
  | .stop => True
  | .root _ _ i => i ∈ H
  | .left s k h => k ∈ H ∧ Paint T φ s ∧ Memory T H φ h
  | .right s h => Paint T φ s ∧ Memory T H φ h

def Accurate (T H : Finset I) (A : I → I → K) : Front I X K → Prop
  | .idle φ _ | .notify φ _ _ | .root φ _ _ _ => Scheme T H φ A
  | .look φ _ b h => Scheme T H φ A ∧ Paint T φ b ∧ Memory T H φ h
  | .back φ _ U h => Scheme T H φ A ∧ Full T φ U ∧ Memory T H φ h

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

