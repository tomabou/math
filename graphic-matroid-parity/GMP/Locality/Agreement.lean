import GMP.Ownership.Grammar
import Mathlib.Data.Finset.Card

/-!
# Partial agreement on arrays, including arrays of records

A layout determines a concrete relation. All scalar leaves, sparse
values and array lengths must agree. For a dense array we can require
all positions to agree, or only the positions listed in a finite set.
The same rule applies recursively at every nested array.
-/

namespace GMP.Execution.Locality

open Ownership Ownership.Layout ScalarTrace

variable {F X Y Z : Type}

abbrev Visible (F : Type) := ∀ X : Type, Layout F X → Prop

def Agree (all : Visible F) (s : Finset ℕ) :
    {X : Type} → Layout F X → X → X → Prop
  | _, .unit, x, y => x = y
  | _, .index, x, y => x = y
  | _, .bit, x, y => x = y
  | _, .field, x, y => x = y
  | _, .sparse, x, y => x = y
  | _, .pair a b, x, y => Agree all s a x.1 y.1 ∧ Agree all s b x.2 y.2
  | _, .table a, x, y =>
    x.size = y.size ∧
      ∀ j, j ∈ s ∨ all _ a → ∀ p : j < x.size, ∀ q : j < y.size, Agree all s a x[j] y[j]

namespace Agree

variable {all : Visible F} {s : Finset ℕ} {a : Layout F X} {b : Layout F Y}

theorem refl (a : Layout F X) (x : X) : Agree all s a x x := by
  induction a with
  | pair _ _ l r => exact ⟨l _,r _⟩
  | table _ ih => exact ⟨rfl,fun _ _ _ _ => ih _⟩
  | _ => rfl

theorem scalar : {X : Type} → (d : Format F false X) →
    ∀ {x y : X}, Agree all s (plain d) x y → x = y
  | _, .unit, _, _, _ => Subsingleton.elim _ _
  | _, .index, _, _, h
  | _, .bit, _, _, h
  | _, .field, _, _, h => by simp only [plain,Agree] at h; exact h
  | _, .pair p q, _, _, h => by
    simp only [plain,Agree] at h
    exact Prod.ext (scalar p h.1) (scalar q h.2)

theorem pair {x x' : X} {y y' : Y} (u : Agree all s a x x') (v : Agree all s b y y') :
    Agree all s (.pair a b) (x,y) (x',y') := ⟨u,v⟩

theorem left {x y : X × Y} (h : Agree all s (.pair a b) x y) :
    Agree all s a x.1 y.1 := h.1

theorem right {x y : X × Y} (h : Agree all s (.pair a b) x y) :
    Agree all s b x.2 y.2 := h.2

theorem size {x y : Array X} (h : Agree all s (.table a) x y) :
    x.size = y.size := h.1

theorem get {x y : Array X} (h : Agree all s (.table a) x y)
    {j : ℕ} (mem : j ∈ s) (p : j < x.size) (q : j < y.size) :
    Agree all s a x[j] y[j] := h.2 j (.inl mem) p q

theorem view {p : ReadView F X Y} (v : ViewAt p a b) {x y : X} (h : Agree all s a x y) :
    Agree all s b (p.run x) (p.run y) := by
  induction v with
  | arg => exact h
  | lit => exact refl _ _
  | fst _ p => exact (p h).left
  | snd _ p => exact (p h).right
  | pair _ _ p q => exact (p h).pair (q h)
  | comp _ _ p q => exact q (p h)

theorem move {p : Transfer F X Y} (v : Moves p a b) {x y : X} (h : Agree all s a x y) :
    Agree all s b (p.run x) (p.run y) := by
  induction v with
  | arg => exact h
  | save v => exact h.pair (view v h)
  | take v => exact view v h
  | fst => exact h.left
  | snd => exact h.right
  | swap => exact h.right.pair h.left
  | assoc => exact h.left.left.pair (h.left.right.pair h.right)
  | unassoc => exact (h.left.pair h.right.left).pair h.right.right
  | split _ _ p q => exact (p h.left).pair (q h.right)
  | comp _ _ p q => exact q (p h)

end Agree

/-- The same set works for all extensions of the set, and for all
inputs matching the original one at those coordinates. -/
def Supported (all : Visible F) (a : Layout F X) (b : Layout F Y)
    (p : X → Log Y) : Prop :=
  ∀ x, ∃ s : Finset ℕ, s.card ≤ (p x).2.count .load ∧
    ∀ t : Finset ℕ, s ⊆ t → ∀ y, Agree all t a x y →
      Agree all t b (p x).1 (p y).1 ∧ (p x).2 = (p y).2

/-- The stronger conclusion of literal equality for scalar expressions. -/
def Observed (all : Visible F) (a : Layout F X) (p : X → Log Y) : Prop :=
  ∀ x, ∃ s : Finset ℕ, s.card ≤ (p x).2.count .load ∧
    ∀ t : Finset ℕ, s ⊆ t → ∀ y, Agree all t a x y → p x = p y

end GMP.Execution.Locality
