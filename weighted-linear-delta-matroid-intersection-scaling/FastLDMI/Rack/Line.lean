import FastLDMI.Pulse.Core

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Rack
open Pulse
noncomputable section
variable {V K U : Type} [DecidableEq V] {n k t : ℕ} {C J : Finset V} {l : List V} {i j h : V}

/-!
A read-only row can use two flat arrays, one of addresses shared by
many rows, and one containing the stored entries. No queries of a
function-valued oracle are allowed inside a row. Every datum used
below has been written before the descriptor is published.

The access implementation has two single-cell loads and one binding.
Its time fits the three basic operations charged by Pulse.read. The
location of the array and the index are local variables in this model.
-/

structure Line (V K : Type) (n : ℕ) where
  address : V → Fin (n+1)
  data : Fin (n+1) → K

namespace Line
/-- Single-index instructions, with no whole-array operation. -/
inductive Fetch (V K : Type) (n : ℕ) : Type → Type 1 where
  | locate (i : V) : Fetch V K n (Fin (n+1))
  | load (j : Fin (n+1)) : Fetch V K n K
  | seq {A B : Type} (x : Fetch V K n A) (y : A → Fetch V K n B) : Fetch V K n B

def interpret (r : Line V K n) : {A : Type} → Fetch V K n A → A × ℕ
  | _,.locate i => (r.address i,1)
  | _,.load j => (r.data j,1)
  | _,.seq x y =>
    let a := interpret r x
    let b := interpret r (y a.1)
    (b.1,a.2+1+b.2)

def get (r : Line V K n) (i : V) :=
  interpret r (.seq (.locate i) .load)

def contents (r : Line V K n) := fun i => (get r i).1

theorem lookup (r : Line V K n) (i : V) :
    (get r i).1 = r.data (r.address i) ∧ (get r i).2 = 3 := ⟨rfl,rfl⟩

theorem read (r : Line V K n) (i : V) : get r i =
    ((Pulse.read r.contents i).val,(Pulse.read r.contents i).time) := rfl

/-- Publish the two pointers. The denotation is a row indexed by V.
All subsequent accesses are implemented by get, as proved in read.
These descriptors never occur as targets of an overwrite. -/
def publish (x : V → Fin (n+1)) (y : Fin (n+1) → K) := do
  let p ← Pulse.join x y
  ref (contents (Line.mk p.1 p.2))

theorem publish_time (x : V → Fin (n+1)) (y : Fin (n+1) → K) : (publish x y).time = 6 := rfl

theorem publish_val (x : V → Fin (n+1)) (y : Fin (n+1) → K) (i : V) :
    (publish x y).val i = y (x i) := rfl

theorem publish_access (x : V → Fin (n+1)) (y : Fin (n+1) → K) (i : V) :
    let a := Pulse.read (publish x y).val i
    (a.val,a.time) = get (Line.mk x y) i := rfl
end Line


end
end FastLDMI.Rack
