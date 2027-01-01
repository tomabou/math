import FastLDMI.Window.Point.Design

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Tourney
open MM (Result)
open Arms.Dag (steps)
variable {V : Type} [DecidableEq V]
  {A B C : Finset (V × V)} {q : V → ℤ} {i j k : V}
  {s t : List V} {r h : V × V} {a b n d : ℕ}
  {u l : ℤ} {z : Option (V × V)} {g : V → V → Result ℤ}

/-- The first child contains the minimum. Only the head of an ordered row
is stored as a contender, and the remaining suffix is shared. -/
inductive Heap (V : Type)
  | empty : Heap V
  | row (j : V) (s : List V) : Heap V
  | fork (z : Option (V × V)) (left right : Heap V) : Heap V

def peek : Heap V → Option (V × V)
  | .empty => none
  | .row _ [] => none
  | .row j (i::_) => some (i,j)
  | .fork z _ _ => z

def key (g : V → V → Result ℤ) (r : V × V) := (g r.1 r.2).value

def Favored (g : V → V → Result ℤ) :
    Option (V × V) → Option (V × V) → Prop
  | _,none => True
  | none,some _ => False
  | some p,some q => key g p ≤ key g q

def cells (j : V) (s : List V) : Finset (V × V) :=
  s.toFinset.image fun i => (i,j)

theorem member : r ∈ cells j s ↔ r.1 ∈ s ∧ r.2 = j := by
  rcases r with ⟨i,k⟩
  simp [cells,eq_comm]

def Ordered (g : V → V → Result ℤ) (j : V) (s : List V) :=
  s.Pairwise (fun i k => (g i j).value ≤ (g k j).value)

inductive Fit (g : V → V → Result ℤ) : ℕ → Finset (V × V) → Heap V → Prop where
  | empty {d} : Fit g d ∅ .empty
  | row {d j s} (safe : s.Nodup) (sorted : Ordered g j s) : Fit g d (cells j s) (.row j s)
  | fork {d A B x y} (left : Fit g d A x) (right : Fit g d B y) (apart : Disjoint A B)
      (least : Favored g (peek x) (peek y)) :
      Fit g (d+1) (A ∪ B) (.fork (peek x) x y)

def Cheap (g : V → V → Result ℤ) := ∀ i j, (g i j).cost ≤ 80

end Tourney

end
end FastLDMI.Gliding
