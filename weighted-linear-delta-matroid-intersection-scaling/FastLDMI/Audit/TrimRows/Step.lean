import FastLDMI.Execution.Steps.Events
import FastLDMI.Blocking.FixedFilter

/-! The input table is held by row references. A mask fetch, a row fetch and a scalar fetch have different address forms. The sum tag and payload are supplied in the coordinate register. -/

namespace FastLDMI.Audit.TrimRows
open LDMI Blocking MM
open scoped Matrix
noncomputable section

variable {T I K A : Type}

inductive Access (T I : Type) where
  | mask (i : T)
  | line (i : Axes T I)
  | fetch (i j : Axes T I)
  | write (i j : Axes T I)
  | publish (i : Axes T I)

inductive Step (T I : Type) where
  | access (a : Access T I)
  | route (i : Axes T I)
  | both (x y : Bool)
  | branch (b : Bool)
  | one | zero
  | load | save | allocate | jump | tag | empty

def Step.kind : Step T I → Steps.Event
  | .access (.write ..) | .access (.publish ..) | .save => .store
  | .access .. => .fetch
  | .route .. | .branch .. => .branch
  | .both .. => .arithmetic
  | .one | .zero | .empty => .literal
  | .load => .load
  | .allocate => .allocate
  | .jump => .jump
  | .tag => .tag

def Step.atCell : Step T I → Option (Access T I)
  | .access a => some a
  | _ => none

structure Run (T I A : Type) where
  value : A
  trace : List (Step T I)

def Run.result (x : Run T I A) : Result A := ⟨x.value,x.trace.length⟩

def Run.addresses (x : Run T I A) := x.trace.filterMap Step.atCell

def Run.execution (x : Run T I A) : Steps.Evaluation A := ⟨x.value,x.trace.map Step.kind⟩

theorem Run.exact (x : Run T I A) : x.execution.Emits x.result.value x.result.cost :=
  ⟨rfl,List.length_map Step.kind⟩

inductive Target (T I : Type) where
  | outer
  | inner (i : Axes T I)

def Target.destination : Target T I → Axes T I → Access T I
  | .outer,j => .publish j
  | .inner i,j => .write i j

end
end FastLDMI.Audit.TrimRows
