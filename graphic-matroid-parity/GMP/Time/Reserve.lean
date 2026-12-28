import GMP.Time.Program

/-!
# Fresh addresses and a sparse index array

Reserving an address range touches none of its cells. Its initial
contents are universally quantified. Programs see only the logical
object. The three operations must be certified using the representation
below. In particular, an untouched cell is never an oracle for a bit.
-/

namespace GMP.Structures.Raw

abbrev State := ℕ × Array ℕ

def cell (a : Array ℕ) (i : ℕ) : ℕ := a[i]?.getD 0
def pos (s : State) (i : ℕ) := cell s.2 (3*i)
def data (s : State) (i : ℕ) := cell s.2 (3*i+1)
def key (s : State) (j : ℕ) := cell s.2 (3*j+2)

def Seen (s : State) (i : ℕ) : Prop := pos s i < s.1 ∧ key s (pos s i) = i

instance (s : State) (i : ℕ) : Decidable (Seen s i) := by unfold Seen; infer_instance

def value (s : State) (i : ℕ) : ℕ := if Seen s i then data s i else 0

structure Valid (n : ℕ) (s : State) : Prop where
  space : 3*n ≤ s.2.size
  small : s.1 ≤ n
  within : ∀ j, j < s.1 → key s j < n
  back : ∀ j, j < s.1 → pos s (key s j) = j

end GMP.Structures.Raw

namespace GMP.Cost

open Structures.Raw

/-- A single owned reference. Its fields are available in specifications,
but cannot be projected by a View or Move of the cost language. -/
structure Sparse where
  size : ℕ
  value : ℕ → ℕ
  outside : ∀ i, size ≤ i → value i = 0
abbrev Backing := ℕ × State

def Sparse.Models (s : Sparse) (a : Backing) :=
  a.1 = s.size ∧ Valid s.size a.2 ∧ ∀ i, Structures.Raw.value a.2 i = s.value i

/-- Compute the address span, create a new reference and mark its
dense prefix empty. The four header operations are saving the base,
advancing the first free address, saving the limit and zeroing the count. -/
def Sparse.reserve (n : ℕ) : Run Sparse :=
  Cost.bind (Cost.mul 3 n) fun _ => (⟨n,fun _ => 0,fun _ _ => rfl⟩,4)

/-- Costs of these two *derived* operations must agree exactly with
the scalar implementation, for every legal backing store. -/
def Sparse.probe (s : Sparse × ℕ) : Run ℕ := (s.1.value s.2,24)

/-- Logical content after a range-checked update. The test in the
formula is the one used by the enclosing branch. -/
def Sparse.changed (s : Sparse) (i v : ℕ) : Sparse :=
  ⟨s.size,fun j => if i = j ∧ i < s.size then v else s.value j,by
    intro j hj
    exact (ite_eq_right (by rintro ⟨rfl,hi⟩; exact Nat.not_lt.mpr hj hi)).trans (s.outside j hj)⟩

@[simp] theorem Sparse.changed_value (s : Sparse) (i v j : ℕ) :
    (s.changed i v).value j = if i = j ∧ i < s.size then v else s.value j := rfl

@[simp] theorem Sparse.changed_size (s : Sparse) (i v : ℕ) :
    (s.changed i v).size = s.size := rfl

def Sparse.setAt (s : Sparse × ℕ × ℕ) : Run Sparse :=
  branch (Cost.lt s.2.1 s.1.size)
    (fun _ => (s.1.changed s.2.1 s.2.2,34))
    (fun _ => ret s.1)

end GMP.Cost
