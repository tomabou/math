import GMP.Queries.Keys.Parity
import GMP.Queries.Digit.System
import GMP.Tour.Parity

/-!
# From tour predicates to computed keys on entire closed walks

At the next digit level it suffices to test the sum of the two old
predicates on the two components of a label. Reversing the first list
does not change its sum. No comparison of occurrence vectors is used.
-/

namespace GMP.Queries.Keys

open GMP.Cost GMP.Structures GMP.Queries.Digit.Dynamic

variable {X Y R : Type} {p : ℕ → X → Y → Bit} {D : Choice X Y}

def Label : ℕ → Type → Type
  | 0, A => A
  | d+1, A => Label d (A × A)

def Choice.walk : (d : ℕ) → {X : Type} → Choice X Y → Choice (Label d X) Y
  | 0, _, D => D
  | d+1, _, D => Choice.walk d D.duplicate

def positions : (d : ℕ) → {X : Type} → (X → List R) → Label d X → List R
  | 0, _, f, x => f x
  | d+1, _, f, x => positions d (both f) x

theorem Realizes.walk {f : X → List R} {g : ℕ → R → Y → Bit}
    (u : Realizes D (fun h x y => ((f x).map fun i => g h i y).sum))
    (x : Scalar Bit X) (y : Scalar Bit Y) (d : ℕ) :
    Realizes (Choice.walk d D)
      (fun h x y => ((positions d f x).map fun i => g h i y).sum) := by
  induction d generalizing X with
  | zero => exact u
  | succ d ih =>
    apply ih (f := both f) _ (.pair x x)
    simpa only [Digit.Dynamic.both,List.map_append,List.map_reverse,List.sum_append,List.sum_reverse]
      using u.duplicate x y

theorem Realizes.walk_original (u : Realizes D p)
    (x : Scalar Bit X) (y : Scalar Bit Y) (d : ℕ) :
    Realizes (Choice.walk d D)
      (fun h x y => ((positions d original x).map fun i => p h i y).sum) := by
  have head : Realizes D (fun h x y => ((original x).map fun i => p h i y).sum) := by
    simpa [original] using u
  exact head.walk x y d

/-- A query uses finitely many tokens, and a row uses finitely many
tokens. The numbers of tokens are fixed by the two template depths. -/
def grid (a b : ℕ) : Choice (Tree a ℕ) (Tree b ℕ) :=
  ((smaller.repeat a).flip.repeat b).flip

def value (a b : ℕ) (h : ℕ) (x : Tree a ℕ) (y : Tree b ℕ) :=
  total (fun w z t =>
    total (fun k i j => if cut k i < cut k j then 1 else 0) a w t z) b h y x

theorem grid_realizes (a b : ℕ) : Realizes (grid a b) (value a b) :=
  (((smaller_realizes.repeat .index .index a).flip).repeat .index (tree_scalar a .index) b).flip

theorem grid_walk (a b d : ℕ) :
    Realizes (Choice.walk d (grid a b)) (fun h x y =>
      ((positions d original x).map fun i => value a b h i y).sum) :=
  (grid_realizes a b).walk_original (tree_scalar a .index) (tree_scalar b .index) d

def leaves : (d : ℕ) → Tree d X → List X
  | 0, x => [x]
  | d+1, x => leaves d x.1 ++ leaves d x.2

theorem total_eq (p : ℕ → X → Y → Bit) (d h : ℕ) (x : Tree d X) (y : Y) :
    total p d h x y = ((leaves d x).map fun i => p h i y).sum := by
  induction d with
  | zero =>
    change X at x
    change p h x y = ([x].map (fun i : X => p h i y)).sum
    simp
  | succ d ih => simp only [total,leaves,List.map_append,List.sum_append,ih]

theorem grid_value (a b h : ℕ) (x : Tree a ℕ) (y : Tree b ℕ)
    (hx : ∀ i ∈ leaves a x, i < 2^h) (hy : ∀ i ∈ leaves b y, i < 2^h) :
    value a b h x y = Tour.query false id (leaves a x) (leaves b y) := by
  unfold value Tour.query
  rw [total_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [total_eq]
  unfold Tour.test
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [cut_exact (hx _ hi),cut_exact (hy _ hj)]
  rfl

end GMP.Queries.Keys
