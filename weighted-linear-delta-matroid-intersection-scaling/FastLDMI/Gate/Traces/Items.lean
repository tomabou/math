import FastLDMI.Gate.View.Program

/-! # An operand log for the concrete view builder

A child entry is exactly one desk transition. Other entries contain
the primitive or already metered routine and its actual operands.
Sequence control is separate. None of these entries is an instruction to
copy a record. The log is a mathematical observation of the computation.
-/
open Matrix LDMI
namespace FastLDMI.Gate.Traces
open Global Global.Finder Polar Bundle Arms Arbor Small Redo
open Platter.Concrete (Settings)
noncomputable section
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 380000
set_option linter.unusedSectionVars false

abbrev Args (V K : Type) (b : ℕ) :=
  (V → V) × V × Fin b × Twig V K × (Fin b → V)

structure Child (V K : Type) where
  b : ℕ
  arg : Args V K b
  answer : Record (Fin b) K
  time : ℕ

inductive Control where
  | next
  | test (b : Bool)
  | empty
  | cons
  | finish
  | descend
  | resume

def Control.ticks : Control → ℕ
  | .next => 1
  | .test _ => 2
  | .empty => 2
  | .cons => 4
  | .finish => 3
  | .descend => 4 + 1 + 1
  | .resume => 1

/-- Closed alternatives for the other calls. Each tag carries just
its data. The implementation and its clock come from the tag. -/
inductive Op (V K : Type) : Type → Type 1 where
  | load {A : Type} : A → Op V K A
  | read {A : Type} : (V → A) → V → Op V K A
  | bit : Finset V → V → Op V K Bool
  | equal : V → V → Op V K Bool
  | either : Bool → Bool → Op V K Bool
  | mask : Op V K (Finset V)
  | children : Finset V → (V → V) → Op V K (List V)
  | labels : ℕ → (V → V) → Op V K (Finset V)
  | arrays (a : Axis V) : Op V K (V ≃ Fin a.len)
  | seed : (V → V) → Matrix V V K → (V → Spoke.Cell V K) → Op V K (Platter.State V K)
  | collect : (V → V) → V → Op V K (List V)
  | vector (l : List V) : Op V K (Fin l.length → V)
  | index {b : ℕ} : (Fin b → V) → Fin b → Op V K (V → Fin b)
  | repair {b n : ℕ} : (V ≃ Fin n) → (Fin b → V) → (V → ℤ) → Spoke.Cell V K →
      Matrix V V K → Matrix (Fin b) (Fin b) K → Op V K (Matrix V V K)
  | commit {b : ℕ} : Platter.State V K → (Fin b → V) → (V → Fin b) → V →
      Record (Fin b) K → Matrix V V K → Op V K (Platter.State V K)
  | showView : (V → V) → Finset V → Finset V → Platter.State V K → Op V K (Platter.View V K)

inductive Item (V K : Type) : Type 1 where
  | control : Control → Item V K
  | op {A : Type} : Op V K A → Item V K
  | issue : Child V K → Item V K

abbrev Log (V K : Type) := List (Item V K)

variable {V K A : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]

def Child.good (d : Settings V K) (x : Child V K) : Prop :=
  d.desk.process x.b x.arg x.answer x.time

/-- The 31 units are proved by `Gate.View.issue_clock`. -/
def Child.charge (x : Child V K) := 31 + x.time

def Op.eval (d : Settings V K) : {A : Type} → Op V K A → Pulse A
  | _, .load x => Pulse.ref x
  | _, .read f i => Pulse.read f i
  | _, .bit H h => Pulse.bit H h
  | _, .equal i h => Pulse.equal d.axis i h
  | _, .either b u => Pulse.either b u
  | _, .mask => Pulse.mask d.axis fun _ => Pulse.ref true
  | _, .children C m => Slate.children d.axis C m
  | _, .labels g m => Platter.Concrete.labels d g m
  | _, .arrays a => OrderTape.arrays a a.indices (.refl _)
  | _, .seed m A z => Platter.seed d.axis m A z
  | _, .collect m h => Platter.collect d.axis m h
  | _, .vector l => Pulse.vector l
  | _, .index e j => Slate.index d.axis (slots _) e j
  | _, .repair π e q z A B => Platter.Concrete.repair d.axis π d.q d.menu d.N e q z A B
  | _, .commit y e idx h u C => Platter.commit y e idx h u C
  | _, .showView m C H y => Platter.showView m C H y

def Item.ticks (d : Settings V K) : Item V K → ℕ
  | .control c => c.ticks
  | .op p => (p.eval d).time
  | .issue x => x.charge

def Item.localFee (d : Settings V K) : Item V K → ℕ
  | .control c => c.ticks
  | .op p => (p.eval d).time
  | .issue _ => 0

def Item.pick : Item V K → Option (Child V K)
  | .issue x => some x
  | _ => none

def bill (d : Settings V K) (l : Log V K) := (l.map (Item.ticks d)).sum
def overhead (d : Settings V K) (l : Log V K) := (l.map (Item.localFee d)).sum
def issued (l : Log V K) := l.filterMap Item.pick
def Valid (d : Settings V K) (l : Log V K) : Prop := ∀ x ∈ issued l, x.good d

end
end FastLDMI.Gate.Traces
