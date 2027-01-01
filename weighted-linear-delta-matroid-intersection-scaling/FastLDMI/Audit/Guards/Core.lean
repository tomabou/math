import FastLDMI.Arms.Dag.Publish
import FastLDMI.Pulse.Core
import FastLDMI.Numeric.Dispatch.Core

/-! # Charges for tests whose outcomes determine the continuation -/

namespace FastLDMI.ControlFlow
open Arms.Dag (Scalar Measured)
noncomputable section
variable {A B : Type}

/-- The full call, including its argument in the concrete application,
is placed at each node. Its reply alone is passed to the continuation. -/
inductive Action : Type → Type 1
  | matrix {A : Type} (q : MM.Result A) : Action A
  | expr {A : Type} (q : Pulse A) : Action A
  | measured {A : Type} (q : Measured A) : Action A
  | numeric {A : Type} (q : Numeric.Dispatch.Value A) : Action A

def Action.reply : Action A → A
  | .matrix q => q.value
  | .expr q => q.val
  | .measured q => q.result
  | .numeric q => q.out

def Action.time : Action A → ℕ
  | .matrix q => q.cost
  | .expr q => q.time
  | .measured q => q.time
  | .numeric q => q.ticks

inductive Event
  | operation (s : Scalar)
  | invoke {A : Type} (u : Action A)

def Event.time : Event → ℕ
  | .operation _ => 1
  | .invoke p => p.time

def duration (l : List Event) := (l.map Event.time).sum

/-- Local scalar operations are grouped at the leaf of a path.
Recursive calls, tests and operands are kept in call order. -/
inductive Block (A : Type) : Type 1
  | finish (v : A) (ops : List Scalar)
  | use {B : Type} (p : Action B) (k : B → Block A)

def Block.run : Block A → MM.Result A
  | .finish v ops => ⟨v,Arms.Dag.steps ops⟩
  | .use p k =>
    let y := (k p.reply).run
    ⟨y.value,p.time + y.cost⟩

def Block.log : Block A → List Event
  | .finish _ ops => ops.map Event.operation
  | .use p k => Event.invoke p :: (k p.reply).log

theorem duration_ops (l : List Scalar) :
    duration (l.map Event.operation) = Arms.Dag.steps l := by
  induction l with
  | nil => rfl
  | cons s l h =>
    change 1 + duration (l.map Event.operation) = l.length + 1
    rw [h,Nat.add_comm]
    rfl

theorem Block.exact_duration (r : Block A) : duration r.log = r.run.cost := by
  induction r with
  | finish v ops => exact duration_ops ops
  | use p k h =>
    change p.time + duration (k p.reply).log = p.time + (k p.reply).run.cost
    rw [h]

theorem Block.subcall {x : Block A} {p : Action B} (h : Event.invoke p ∈ x.log) :
    p.time ≤ x.run.cost := by
  rw [← x.exact_duration]
  unfold duration
  exact List.single_le_sum (fun t _ => Nat.zero_le t) _ (List.mem_map_of_mem h)

end
end FastLDMI.ControlFlow
