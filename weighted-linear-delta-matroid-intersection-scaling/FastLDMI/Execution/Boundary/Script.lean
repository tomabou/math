import FastLDMI.Execution.Boundary.Method

/-! # The interpreter for local registers, table operations and typed calls -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 280000

variable {A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
variable {p : Bank m i K}

/-- Each constructor labels one elementary operation. -/
inductive UnitOp where
  | load | store | project | tag | seal | literal | branch
  | setup | index | test | advance | fetch | write
  | add | sub | negate | half
  deriving DecidableEq

inductive Line (m i : ℕ) (K : Type) : Type 1 where
  | unit (u : UnitOp)
  | method {A : Type} (k : Method m i K A)

abbrev Tape (m i : ℕ) (K : Type) := List (Line m i K)

structure Script (p : Bank m i K) (A : Type) where
  private mk ::
  value : A
  tape : Tape m i K

namespace Script

def seq (x : Script p A) (f : A → Script p B) : Script p B :=
  let y := f x.value
  ⟨y.value,x.tape ++ .unit .store :: y.tape⟩

instance : Bind (Script p) := ⟨seq⟩

def slot (a : A) : Script p A := ⟨a,[.unit .load]⟩
def build (a : A) : Script p A := ⟨a,[.unit .seal]⟩
def present (a : A) : Script p (Option A) := ⟨some a,[.unit .tag]⟩
def truth (a : Bool) : Script p Bool := ⟨a,[.unit .literal]⟩
def zero : Script p ℤ := ⟨0,[.unit .literal]⟩

def left (z : A × B) : Script p A := ⟨z.1,[.unit .load,.unit .project]⟩
def right (z : A × B) : Script p B := ⟨z.2,[.unit .load,.unit .project]⟩
def pair (x : A) (y : B) : Script p (A × B) :=
  ⟨(x,y),[.unit .load,.unit .load,.unit .write,.unit .write]⟩
def choose (b : Bool) (l r : Unit → Script p A) : Script p A :=
  let y := if b then l () else r ()
  ⟨y.value,.unit .load :: .unit .branch :: y.tape⟩
def view (s : A ⊕ B) (l : A → Script p C) (r : B → Script p C) : Script p C :=
  let y := Sum.elim l r s
  ⟨y.value,.unit .tag :: .unit .branch :: .unit .load :: y.tape⟩

def get (a : B → A) (j : B) : Script p A :=
  ⟨a j,[.unit .load,.unit .index,.unit .fetch]⟩
def bit [DecidableEq B] (a : Finset B) (j : B) : Script p Bool :=
  ⟨decide (j ∈ a),[.unit .load,.unit .index,.unit .fetch]⟩
def add (x y : ℤ) : Script p ℤ := ⟨x+y,[.unit .load,.unit .load,.unit .add]⟩
def sub (x y : ℤ) : Script p ℤ := ⟨x-y,[.unit .load,.unit .load,.unit .sub]⟩
def neg (x : ℤ) : Script p ℤ := ⟨-x,[.unit .load,.unit .negate]⟩
def half (x : ℤ) : Script p ℤ := ⟨x/2,[.unit .load,.unit .store,.unit .half]⟩

def sweep (f : B → Script p A) : List B → Tape m i K
  | [] => [.unit .test]
  | j::l => [.unit .test,.unit .index] ++ (f j).tape ++
      [.unit .write,.unit .advance] ++ sweep f l

def rows (f : B → Script p A) (d : Axis B) : Tape m i K :=
  [.unit .setup,.unit .load,.unit .index] ++ sweep f d.indices

def table (d : Axis B) (f : B → Script p A) : Script p (B → A) :=
  ⟨fun j => (f j).value,rows f d⟩

def mask [DecidableEq B] (d : Axis B) (f : B → Script p Bool) : Script p (Finset B) :=
  ⟨d.bits (fun j => (f j).value),rows f d⟩

def invoke [Field K] [DecidableEq K] (k : Method m i K A) : Script p A :=
  ⟨(run p k).val,[.method k]⟩

end Script

end
end FastLDMI.Boundary
