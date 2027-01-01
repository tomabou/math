import FastLDMI.Audit.Outside.Observe

/-!
# Right-to-left requests for the selected prefix

A request has no argument indicating whether it should produce a wire.
The outlet asks once. A stage asks its predecessor only after an empty
poll. The returned message updates its local state, and a successful
send stops the request immediately, even at the end of the source.

The trace map annotates the deferred stores on the return stack. Its
argument is never used for a branch, nor is evaluation of a supplied
function a primitive. The installed stream starts with `input`.
Every extended stream uses just `emit` below, composing frames in
execution order, each of them paid for by `attach`.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once.Pull
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section

structure Stream (A : Type) where
  State : Type
  Trace : Type
  Step : State → Option (A × State) → (Trace → Trace) → ℕ → Prop

variable {A : Type}

def Fixed (c : Stream A) :=
  ∀ {s x y f g k m}, c.Step s x f k → c.Step s y g m → x = y ∧ f = g ∧ k = m

/-- `Read` is an induction invariant for a prefix, not an instruction
to read until the prescribed answer emerges. A successful prefix stops
without requesting the next message from the source. -/
inductive Read (c : Stream A) : c.State → List A → Bool → (c.Trace → c.Trace) → ℕ → Prop
  | cold {s f k} : c.Step s none f k → Read c s [] false f k
  | hot {s} : Read c s [] true id 0
  | cons {s x t f k xs w g m} : c.Step s (some (x,t)) f k → Read c t xs w g m →
      Read c s (x::xs) w (f ∘ g) (k+m)

inductive Cell (A : Type) : List A → Option (A × List A) → (Unit → Unit) → ℕ → Prop
  | nil : Cell A [] none id 0
  | cons {x xs} : Cell A (x::xs) (some (x,xs)) id 0

/-- Inspecting the input node and passing a message are included in
`askInput` of the requester, also when that requester is the outlet. -/
def input (A : Type) : Stream A := ⟨List A,Unit,Cell A⟩

theorem fixed_input (A : Type) : Fixed (input A) := by
  unfold Fixed input
  dsimp only
  intro s x y f g k m h e
  cases h <;> cases e <;> exact ⟨rfl,rfl,rfl⟩

theorem read_input (xs : List A) (w : Bool) :
    Read (input A) xs xs w id 0 := by
  induction xs with
  | nil => cases w
           · exact .cold Cell.nil
           exact .hot
  | cons x xs ih => exact .cons Cell.cons ih

variable {c : Stream A} {s t : c.State} {f : c.Trace → c.Trace}
    {xs : List A} {w : Bool} {m : ℕ}

theorem before (r : Read c t xs w f m) (q : xs = [] → w = false)
    (u : c.Trace → c.Trace) (j : ℕ)
    (e : ∀ {y g k}, c.Step t y g k → c.Step s y (u ∘ g) (j+k)) :
    Read c s xs w (u ∘ f) (j+m) := by
  cases r with
  | cold h => exact .cold (e h)
  | hot => cases q rfl
  | cons a h => rw [← Nat.add_assoc,← Function.comp_assoc]; exact .cons (e a) h

variable {I K D P Q : Type} [LinearOrder I] [Field K]
    {α : Cable I P} {β : Cable I Q} {u : Chip I K α β}
    {M : Station.Inbox I K}


theorem ending {t : u.State} {xs : List α.Wire} {ys : List β.Wire} {z : Result (List u.Note)}
    (l : Line u M t xs ys w z) : ys = [] → w = false := by
  induction l with
  | wait => exact fun _ => rfl
  | receive _ _ _ ih => exact ih
  | @send s t e xs ys w notes p r a b ih =>
    cases h : e.message
    · exact ih
    simp [optPush]
  | hit => simp

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once.Pull
