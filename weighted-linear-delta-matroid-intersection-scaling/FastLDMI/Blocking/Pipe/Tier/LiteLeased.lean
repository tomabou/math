import FastLDMI.Blocking.Pipe.Tier.LitePledged

/-! Maintain both permission sets, keeping track of the very pulse at which each new reservation is made. -/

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
variable {G C E C₁ E₁ : Finset I} {κ κ₁ : Option I}
    {st₁ : Station rq I K} {p₁ : Physical I X K}
    {u₁ : Locker rq I K} {m₀ : Station.Inbox I K}
namespace Station

def Leased (w : Zone I X K) (G : Finset I) (p : Physical I X K) :=
  Provisioned w.plan w.T w.matrix p.1.1 G p.2.1 p.2.2 p.1.2

theorem Leased.need (h : Leased w G p₀) {g : (Shipment I X K) → Physical I X K}
    (t : desk w p₀ = .need g) (z : (Shipment I X K)) :
    Leased w G (g z) ∧ (g z).1.1 = grant w.plan w.T p₀.1.1 z := by
  have k := raw_covered w h
  unfold desk materialize inspectB at t
  cases b : rawNext (w.granted p₀.1.1) p₀.2.2 p₀.1.2 with
  | some a => simp only [b] at t;contradiction
  | none =>
    simp only [b] at t
    cases t
    rw [b,report] at k
    unfold Leased at h
    rw [h.access.local] at k
    cases e : followB w.flag w.matrix w.sources w.live w.plan p₀.1.2 with
    | give => rw [e] at k;contradiction
    | need g =>
      refine ⟨?_,rfl⟩
      dsimp only [Leased,acquire]
      rw [takeInput_eq e]
      exact h.need e

theorem Leased.give (h : Leased w G p₀) (t : desk w p₀ = .give j₀ p₁) :
    Leased w (expand G j₀.column) p₁ ∧ p₁.1.1 = p₀.1.1 := by
  have k := raw_covered w h
  unfold desk materialize inspectB at t
  cases b : rawNext (w.granted p₀.1.1) p₀.2.2 p₀.1.2 with
  | none => simp only [b] at t;contradiction
  | some a =>
    rcases a with ⟨r,f⟩
    simp only [b] at t
    cases t
    rw [b,report] at k
    unfold Leased at h
    rw [h.access.local] at k
    cases e : followB w.flag w.matrix w.sources w.live w.plan p₀.1.2 with
    | need => rw [e] at k;contradiction
    | give a d =>
      rw [e] at k
      obtain ⟨rfl,rfl⟩ : relayPulse (resolve w.H) j₀ = a ∧ f = d := by
        simpa [relayOut,poll] using k
      have v := rawKeys_eq (w:=w.granted p₀.1.1) (cold:=p₀.2.1) (ps:=p₀.2.2) h.access
      refine ⟨?_,rfl⟩
      dsimp only [Leased]
      rw [←Prod.eta p₀.2] at v
      rw [v]
      have d' := h.give e
      exact d'


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

