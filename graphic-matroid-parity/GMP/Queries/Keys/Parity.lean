import GMP.Queries.Keys.Less
import GMP.Queries.Digit.Walk

/-!
# Compiling parity of bounded comparison formulae

We keep tests for the two possible answers so that complementation
is a swap. The expansion of a sum uses exactly the two cases of
each binary answer. It is used only at fixed depth.
-/

namespace GMP.Queries.Keys

open GMP.Cost GMP.Structures

structure Choice (X Y : Type) where
  nz : Test X Y
  zero : Test X Y

variable {X Y V W : Type}
  {D E : Choice X Y} {p q : ℕ → X → Y → Bit}

structure Realizes (D : Choice X Y) (p : ℕ → X → Y → Bit) : Prop where
  left : D.nz.Small
  right : D.zero.Small
  nonzero : ∀ h x y, D.nz.Hit h x y ↔ p h x y ≠ 0
  vanish : ∀ h x y, D.zero.Hit h x y ↔ p h x y = 0

def Choice.sum (D E : Choice X Y) : Choice X Y :=
  ⟨(D.nz.and E.zero).or (D.zero.and E.nz),
   (D.zero.and E.zero).or (D.nz.and E.nz)⟩

def Choice.pre (D : Choice X Y) (a : V → X) (b : W → Y) : Choice V W :=
  ⟨D.nz.reindex a b,D.zero.reindex a b⟩

theorem Realizes.sum (u : Realizes D p) (v : Realizes E q)
    (x : Scalar Bit X) (y : Scalar Bit Y) :
    Realizes (D.sum E) (fun h a b => p h a b + q h a b) := by
  refine ⟨(u.left.and v.right x y).or (u.right.and v.left x y) x y,
    (u.right.and v.right x y).or (u.left.and v.left x y) x y,?_,?_⟩
  · intro h a b
    simp only [Choice.sum,Test.hit_or,Test.hit_and,u.nonzero,v.nonzero,u.vanish,v.vanish]
    exact (by decide : ∀ a b : Bit, (a ≠ 0 ∧ b = 0 ∨ a = 0 ∧ b ≠ 0) ↔ a+b ≠ 0) _ _
  · intro h a b
    simp only [Choice.sum,Test.hit_or,Test.hit_and,u.nonzero,v.nonzero,u.vanish,v.vanish]
    exact (by decide : ∀ a b : Bit, (a = 0 ∧ b = 0 ∨ a ≠ 0 ∧ b ≠ 0) ↔ a+b = 0) _ _

theorem Realizes.pre (u : Realizes D p) (x : Scalar Bit X) (y : Scalar Bit Y)
    {a : V → X} {b : W → Y} (l : View Bit a) (r : View Bit b) :
    Realizes (D.pre a b) (fun h i j => p h (a i) (b j)) :=
  ⟨u.left.reindex x y l r,u.right.reindex x y l r,
    fun h i j => u.nonzero h (a i) (b j),fun h i j => u.vanish h (a i) (b j)⟩

def smaller : Choice ℕ ℕ := ⟨less,less.flip.or equal⟩

theorem smaller_realizes :
    Realizes smaller (fun h x y => if cut h x < cut h y then 1 else 0) := by
  refine ⟨less_small,less_small.flip.or equal_small .index .index,?_,?_⟩
  · intro h x y; simp [smaller]
  · intro h x y; simp [smaller,Test.hit_or,Test.hit_flip]; omega

def Choice.flip (D : Choice X Y) : Choice Y X := ⟨D.nz.flip,D.zero.flip⟩

theorem Realizes.flip (u : Realizes D p) :
    Realizes D.flip (fun h y x => p h x y) :=
  ⟨u.left.flip,u.right.flip,fun h y x => (D.nz.hit_flip h x y).trans (u.nonzero h x y),
    fun h y x => (D.zero.hit_flip h x y).trans (u.vanish h x y)⟩

def Choice.duplicate (D : Choice X Y) : Choice (X × X) Y :=
  (D.pre Prod.fst id).sum (D.pre Prod.snd id)

theorem Realizes.duplicate (u : Realizes D p) (x : Scalar Bit X) (y : Scalar Bit Y) :
    Realizes D.duplicate (fun h a b => p h a.1 b + p h a.2 b) :=
  (u.pre x y (.fst .arg) .arg).sum (u.pre x y (.snd .arg) .arg) (.pair x x) y

def Tree : ℕ → Type → Type
  | 0, T => T
  | d+1, T => Tree d T × Tree d T

theorem tree_scalar (d : ℕ) (x : Scalar Bit X) : Scalar Bit (Tree d X) := by
  induction d with
  | zero => exact x
  | succ d ih => exact .pair ih ih

def Choice.repeat (D : Choice X Y) : (d : ℕ) → Choice (Tree d X) Y
  | 0 => D
  | d+1 => (D.repeat d).duplicate

def total (p : ℕ → X → Y → Bit) : (d : ℕ) → ℕ → Tree d X → Y → Bit
  | 0, h, x, y => p h x y
  | d+1, h, x, y => total p d h x.1 y + total p d h x.2 y

theorem Realizes.repeat (u : Realizes D p) (x : Scalar Bit X) (y : Scalar Bit Y) (d : ℕ) :
    Realizes (D.repeat d) (total p d) := by
  induction d with
  | zero => exact u
  | succ d ih => exact ih.duplicate (tree_scalar d x) y

end GMP.Queries.Keys
