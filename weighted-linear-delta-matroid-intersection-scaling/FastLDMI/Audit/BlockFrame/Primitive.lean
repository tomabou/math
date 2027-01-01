import FastLDMI.Execution.Steps.Events
import FastLDMI.DTree.Blocks

/-! The cache is a dense row table. Each row lookup, element lookup and field subtraction carries its operands. A trace records the order, independently of the return value. -/

namespace FastLDMI.Audit.BlockFrame
open LDMI DTree Arbor Tier
open scoped Matrix
noncomputable section

variable {T I U V W K A : Type}

inductive Step (V K : Type) where
  | load | store | literal | tag | branch | jump | index | allocate
  | row (i : V)
  | get (i j : V)
  | sub (x y : K)

def Step.event : Step V K → Steps.Event
  | .load => .load
  | .store => .store
  | .literal => .literal
  | .tag => .tag
  | .branch => .branch
  | .jump => .jump
  | .index => .index
  | .allocate => .allocate
  | .row .. | .get .. => .fetch
  | .sub .. => .field

def Step.label : Step V K → Arms.Dag.Scalar
  | .branch | .jump => .jump
  | .store | .allocate => .write
  | .sub .. => .add
  | _ => .read

def Step.address : Step V K → Option (V × V)
  | .get i j => some (i,j)
  | _ => none

structure Run (V K A : Type) where
  value : A
  trace : List (Step V K)

def Run.result (p : Run V K A) : MM.Result A := ⟨p.value,p.trace.length⟩

def Run.accesses (p : Run V K A) := p.trace.filterMap Step.address

def Run.execution (p : Run V K A) : Steps.Evaluation A := ⟨p.value,p.trace.map Step.event⟩

theorem Run.exact (p : Run V K A) : p.execution.Emits p.result.value p.result.cost :=
  ⟨rfl,List.length_map Step.event⟩

/-- The only possible forms of the two cache addresses. The terminal
subtype carries a stored index and its certificate is erased. -/
inductive Key (T I : Type) where
  | choice (a b : T) (second : Bool)
  | terminal (s : Finset T) (i : s)
  | direct (j : Axes T I)

def Key.value : Key T I → Axes T I
  | .choice a b s => .inl (if s then b else a)
  | .terminal _ i => .inl i.val
  | .direct j => j

/-- Two input slots, a branch or entry jump, the two parts of a
tagged index and one write to the address register. -/
def Key.resolve (k : Key T I) : Run (Axes T I) K (Axes T I) :=
  match k with
  | .choice a b s =>
    ⟨.inl (if s then b else a),[.load,.tag,.branch,.load,.literal,.store]⟩
  | .terminal _ i => ⟨.inl i.val,[.load,.load,.jump,.load,.literal,.store]⟩
  | .direct j => ⟨j,[.load,.load,.jump,.tag,.load,.store]⟩

theorem Key.resolve_value (k : Key T I) : (k.resolve (K:=K)).value = k.value := by
  cases k <;> rfl

end
end FastLDMI.Audit.BlockFrame
