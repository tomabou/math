import FastLDMI.Blocking.Pipe.Tier.LiteService

/-! Shared mask operands in replay. The most recent node is at the head of the list. References are zero-based creation numbers. -/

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

inductive Gate (I : Type) where
  | empty
  | atom (i : I)
  | join (a b : ℕ)

namespace Gate

def run (v : ℕ → Finset I) : Gate I → Finset I
  | .empty => ∅
  | .atom i => {i}
  | .join a b => v a ∪ v b

def legal (n : ℕ) : Gate I → Prop
  | .empty | .atom _ => True
  | .join a b => a < n ∧ b < n

end Gate

abbrev Circuit (I : Type) := List (Gate I)

def SameClass (χ : I → I) (U : Finset I) := ∀ i ∈ U, ∀ j ∈ U, χ i = χ j

namespace Circuit

def eval : Circuit I → ℕ → Finset I
  | [],_ => ∅
  | x::xs,a => if a = xs.length then x.run (eval xs) else eval xs a

def sound : Circuit I → Prop
  | [] => True
  | x::xs => x.legal xs.length ∧ sound xs

def grouped (g : Circuit I) (refs : List ℕ) (φ : I → I) :=
  ∀ a ∈ refs, SameClass φ (eval g a)

end Circuit

/-- The vector in a reservation is a handle to a stored vector or a delayed column view. -/
inductive LayoutPlan (I K : Type)
  | base (i j : I)
  | add (i : I) (inside : LayoutPlan I K)
  | put (a : ℕ) (H : Finset I) (x : I → K) (inside : LayoutPlan I K)

namespace LayoutPlan

def valid (n : ℕ) : LayoutPlan I K → Prop
  | .base .. => True
  | .add _ q => q.valid n
  | .put a _ _ q => a < n ∧ q.valid n

def words : LayoutPlan I K → ℕ
  | .base .. => 1
  | .add _ q => 1 + q.words
  | .put _ _ _ q => 1 + q.words

inductive Agrees (g : Circuit I) (T : Finset I) (χ : I → I) :
    LayoutPlan I K → Plan I K → Prop
  | base (i j) : Agrees g T χ (.base i j) (.base i j)
  | add {i q p} : Agrees g T χ q p → Agrees g T χ (.add i q) (.add i p)
  | put {a U H x q p} : Circuit.eval g a ⊆ T →
      (Circuit.eval g a).image χ = U.image χ → SameClass χ U →
      Agrees g T χ q p → Agrees g T χ (.put a H x q) (.put U H x p)

end LayoutPlan

structure Chart (D I K : Type) where
  board : Circuit I
  roots : List ℕ
  selection : Option (Bid D I K × LayoutPlan I K)

namespace Chart
variable {D : Type}

def size (z : Chart D I K) :=
  z.board.length + z.roots.length +
    (match z.selection with | none => 0 | some (_,q) => q.words)

structure Safe (z : Chart D I K) (T : Finset I) : Prop where
  circuit : Circuit.sound z.board
  live : ∀ a ∈ z.roots, a < z.board.length ∧ Circuit.eval z.board a ⊆ T
  plan : ∀ b q, z.selection = some (b,q) → q.valid z.board.length

def Selects (z : Chart D I K) (T : Finset I) (χ : I → I)
    (winner : Option (Hit D I K)) :=
  (z.selection = none ∧ winner = none) ∨
  ∃ h q, z.selection = some (h.request,q) ∧ winner = some h ∧
    LayoutPlan.Agrees z.board T χ q h.plan

structure Encodes (z : Chart D I K) (A : I → I → K) (S L : Finset I)
    (φ ψ : I → I) (winner : Option (Hit D I K)) : Prop where
  safe : z.Safe (L \ S)
  groups : ∃ us : List (Finset I),
    (∀ U ∈ us, ∃ p, Dye A S L U p) ∧
    ∀ χ : I → I, Coarse (L \ S) φ χ →
      (Circuit.grouped z.board z.roots χ ↔ ∀ U ∈ us, SameClass χ U)
  selected : ∀ χ : I → I, Coarse (L \ S) φ χ →
    Circuit.grouped z.board z.roots χ →
    Coarse (L \ S) ψ χ ∧ z.Selects (L \ S) χ winner

end Chart

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

