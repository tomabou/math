import FastLDMI.Blocking.Pipe.Scalar.Agreement

/-! A simulation compares only emitted messages and the next action. Its state relation is a proof invariant. No operation searches for a related state during execution. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}



local notation "Ta" => ActiveTape X I K
local notation "Cu" => Cursor I X K
local notation "Tb" => TaskB I X K
local notation "Fa" => Face I X K
local notation "Pt" => Packet I X K
local notation "Ln" => Lane I K
local notation "Mt" => Mail X I K
local notation "Cl" => X → Option I
local notation "Pl" => List (Option I)

variable {src dst : Cursor I X K} {s₀ s₁ : ActiveTape X I K} {q₀ q₁ : TaskB I X K}
    {cold : X → Option I} {ps : List (Option I)} {G : Finset I}
    {ep : Pulse I (Mail X I K)} {tk : Chit I X K} {z : Shipment I X K}
    {r : Physical I X K}

structure Sim (p : Driver I P Q R) (q : Driver I P Q J)
    (f : P → P) (g : Q → Q) (rel : R → J → Prop) : Prop where
  need : ∀ {s x u}, rel s x → p s = .need u →
    ∃ v, q x = .need v ∧ ∀ z, rel (u (f z)) (v z)
  give : ∀ {s x e t}, rel s x → p s = .give e t →
    ∃ y v, q x = .give y v ∧ e = relayPulse g y ∧ rel t v

def materialize (read : R × P → R) (look : R → Output I Q R) :
    Driver I P Q R :=
  fun r => match look r with
  | some (e,s) => .give e s
  | none => .need (fun x => read (r,x))

theorem materialize_eq (p : Driver I P Q R) :
    materialize (accept p) (report p) = p := by
  funext s
  unfold materialize report accept
  dsimp only
  cases p s <;> rfl

theorem Sim.refl (p : Driver I P Q R) : Sim p p id id Eq where
  need := by
    rintro s _ u rfl h
    exact ⟨u,h,fun _ => rfl⟩
  give := by
    rintro s _ e t rfl h
    refine ⟨e,t,h,?_,rfl⟩
    cases e; simp [relayPulse]

def credit (w : Zone I X K) : CargoB I X K :=
  dropB w.flag w.matrix w.sources w.live w.plan

def desk (w : Zone I X K) : Driver I (Shipment I X K) Mt (Physical I X K) :=
  materialize (fun z => acquire w.plan w.T z.1 z.2)
    (fun r => inspectB (w.granted r.1.1) r)

def enough (w : Zone I X K) (x : Finset I × Cu) (r : Physical I X K) :=
  x = r.1 ∧ ∃ G, Provisioned w.plan w.T w.matrix r.1.1 G r.2.1 r.2.2 r.1.2

theorem raw_covered (w : Zone I X K)
    (v : Provisioned w.plan w.T w.matrix r.1.1 G r.2.1 r.2.2 r.1.2) :
    relayOut (resolve w.H) id (rawNext (w.granted r.1.1) r.2.2 r.1.2) =
      report (followB w.flag (restricted r.1.1 w.matrix) w.sources w.live w.plan) r.1.2 :=
  rawNext_eq (w:=w.granted r.1.1) v

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
