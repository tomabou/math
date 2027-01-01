import FastLDMI.Blocking.Pipe.Tier.LiteIntegration

/-! The paid set C consists of settled deliveries. E accumulates additional requests in the current burst. Only C supports direct loads. -/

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

def Pledged (C : Finset I) (k : Option I) := ∀ i, k = some i → i ∈ C

theorem Pledged.more (x : Pledged C κ) (h : C ⊆ E) : Pledged E κ :=
  fun _ p => h (x _ p)

theorem from_register (C : Finset I) (k : Option I) : Pledged (expand C k) k := by
  intro i p
  rw [p]
  exact mem_insert_self ..

theorem expand_limit (h : C ⊆ E) (u : Pledged E κ) : expand C κ ⊆ E := by
  cases κ with
  | none => exact h
  | some i => exact insert_subset (u _ rfl) h

theorem expand_billed (C : Finset I) (e : Pulse I Q) :
    expand C e.column = e.bill.stock C := by
  rw [←register_eq]
  cases e.column <;> rfl

structure Cleared (w : Zone I X K) (C : Finset I) (z : (Shipment I X K)) : Prop where
  raw : Pledged C z.2
  one : Pledged C (preA w.plan w.T z)
  two : Pledged C (preB w.plan w.T z)

theorem Cleared.protected (h : Cleared w C cell) : Cleared w C (protect w.H cell) := by
  rcases cell with ⟨k,t⟩
  cases k with
  | leaf | item => exact h
  | fork i =>
    simp only [protect]
    split
    · exact h
    exact ⟨h.raw,h.one,h.two⟩

theorem Cleared.limit (h : Cleared w C cell) (t : G ⊆ C) :
    grant w.plan w.T G cell ⊆ C :=
  expand_limit (expand_limit (expand_limit t h.raw) h.one) h.two


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

