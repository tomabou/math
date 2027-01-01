import FastLDMI.Blocking.Pipe.Tier.LiteStock

/-! Driver-level locality types for the two nontrivial stages and their intervening forwarding stages. -/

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

variable [Fintype I] [Fintype X]

theorem Causal.carted {P Q R : Type} {p : Driver I P Q R}
    {a : P → Prop} {b : Q → Prop} {z : R → Prop} (h : Causal p a b z) :
    Causal (cart p) a (fun y => b y.1) z := by
  apply causal
  intro s n
  unfold cart
  cases g : p s with
  | need f => exact h.take _ _ n g
  | give e t =>
    obtain ⟨u,v⟩ := h.send _ _ _ n g
    refine ⟨u,?_⟩
    intro y l
    cases k : e.message with
    | none => simp [k] at l
    | some x =>
      simp [k] at l
      subst y
      exact v _ k

theorem Causal.relay {P : Type} (a : P → Prop) (f : P → Option I) :
    Causal (prefetch f) a a (fun s => ∀ x ∈ s, a x) := by
  apply causal
  intro s t
  cases s with
  | none =>
    rintro x m y e
    cases e;exact m
  | some x => exact ⟨by simp,t⟩

def LocalDesk (w : Zone I X K) (r : Physical I X K) :=
  Care w.plan w.T w.matrix r.1.2

theorem local_desk (w : Zone I X K) :
    Causal (desk w) (Ticket w.H) Any (LocalDesk w) := by
  apply causal
  intro r g
  unfold desk materialize
  dsimp only
  split
  next p a =>
    rcases p with ⟨e,u⟩
    refine ⟨?_,fun _ _ => trivial⟩
    rw [inspectB] at a
    split at a
    · contradiction
    next h s f =>
      cases a
      exact raw_ok (w:=w.granted r.1.1) g f
  exact fun _ h => take_ok g h

theorem local_front (w : Zone I X K) :
    Causal (front w) Any (Ticket w.H) (Accurate w.T w.H w.matrix) :=
  (forecast w.matrix w.diag w.T w.plan).carted

theorem local_initial (g : Scheme w.T w.H w.plan.base w.matrix) (μ : List X) :
    LocalDesk w (prepared w μ) := ⟨Subset.rfl,g⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

