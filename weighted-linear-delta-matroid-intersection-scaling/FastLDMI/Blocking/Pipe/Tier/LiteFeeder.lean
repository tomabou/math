import FastLDMI.Blocking.Pipe.Tier.LiteAdapters

/-! A prefetch relay retains a single item. The same address labels the physical pulse and the proof-side transfer. -/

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
open Hardware
namespace Hardware

def feeder (α β : Cable I P) (g : α.Wire → Option I) (send : α.Wire → β.Wire) :
    Chip I K α β where
  State := Option α.Wire
  Note := Unit
  bank _ := 0
  poll _ u := match u with
    | none => ⟨(none,[]),localOps 1 1 1⟩
    | some x => ⟨(some (⟨some (send x),g x,false⟩,none),[]),
        callWith 1+invoiceTime+localOps 4 1 10⟩
  take _ _ x := ⟨(some x,[]),localOps 1 1 2⟩

def feeder_ok (s : Domain I) (A : I → I → K) (q : Room d)
    (α β : Cable I P) (f : P → Option I) (g : α.Wire → Option I)
    (send : α.Wire → β.Wire)
    (paid : ∀ {C E x y}, C ⊆ E → α.rel C x y →
      f x = g y ∧ β.rel (expand E (f x)) x (send y)) :
    Realizes s A (sendOne f q invoiceTime (by decide)) (feeder α β g send) where
  mark _ := []
  valid C _ := Option.Rel (α.rel C)
  grow := by
    intro C E C' E' s z u _ a
    cases a with
    | none => exact .none
    | some a => exact .some (α.grow u a)
  wait := by
    intro C E M x y k _ _ h t
    cases h <;> cases t
    rfl
  need := by
    intro C E M x y k u v _ _ h t a
    cases h <;> cases t
    exact ⟨.some a,rfl,rfl,Credit.neutral ..⟩
  give := by
    intro C E M x y e r h _ m t
    cases m with
    | none => contradiction
    | @some i j l =>
      cases t
      obtain ⟨k,z⟩ := paid h l
      refine ⟨⟨some (send j),g j,false⟩,none,rfl,⟨k,rfl,.some ?_⟩,.none,Credit.neutral ..⟩
      rw [←Station.expand_billed]
      exact z
  one _ := Nat.zero_le _


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

