import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Executable loops for the extension algorithm.

A timestamp counts an upper allowance for local instructions on each
visited loop body. Arguments/results are words, field elements or handles
to arrays. A word operation, reference, allocation step, loop test, jump,
load or store costs one; similarly for 0, 1, +, -, *, equality and two
for division (the extra step checks for zero). A lifted matrix is
materialized once by traversing its rows, then columns. The sum computing
the bill is instrumentation, independent of the scalar algorithms.
-/
set_option autoImplicit false
namespace Rank2.UniformExtension

structure Meter (α : Type) where
  val : α
  work : ℕ

variable {α β : Type} {n w u : ℕ}

namespace Meter

/-- Iterate over the next index and append its allowance to a running bill. -/
def costs : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => costs n (fun i => f i.castSucc) + f (Fin.last n)

theorem costs_sum (f : Fin n → ℕ) : costs n f = ∑ i, f i := by
  induction n with
  | zero => simp [costs]
  | succ n ih => rw [costs, Fin.sum_univ_castSucc, ih]

/-- Allocate n entries; iterate in increasing order and store returned values.
16 per element allows allocation/store, index calculations, loop and call;
four for entry, pointer setup and exit. The application outside this loop
is a read from already computed storage. -/
def tab (f : Fin n → Meter α) : Meter (Fin n → α) :=
  let a := Vector.ofFn f
  ⟨fun i => a[i.val].val,4 + costs n (fun i => a[i.val].work + 16)⟩

@[simp] theorem tab_val (f : Fin n → Meter α) (i : Fin n) :
    (tab f).val i = (f i).val := by simp [tab]

theorem tab_bill (f : Fin n → Meter α) : (tab f).work = 4 + ∑ i, ((f i).work + 16) := by
  simp [tab, costs_sum]

theorem tab_bound {f : Fin n → Meter α} (h : ∀ i, (f i).work ≤ w) :
    (tab f).work ≤ 4+n*(w+16) := by
  rw [tab_bill]
  exact Nat.add_le_add_left ((Finset.sum_le_sum (fun i _ => Nat.add_le_add_right (h i) 16)).trans
    (by simp)) _

end Meter

abbrev Sq (n : ℕ) (α : Type) := Matrix (Fin n) (Fin n) α

/-- In particular the returned matrix is a view of a fully populated array,
not a recipe to recompute an entry. -/
def grid (f : Fin n → Fin n → Meter α) : Meter (Sq n α) :=
  let a := Meter.tab (fun i => Meter.tab (f i))
  ⟨Matrix.of a.val,a.work⟩

@[simp] theorem grid_val (f : Fin n → Fin n → Meter α) (i j : Fin n) :
    (grid f).val i j = (f i j).val := by simp [grid]

def gridTime (n w : ℕ) := 4+n*(4+n*(w+16)+16)

theorem grid_bound {f : Fin n → Fin n → Meter α} (h : ∀ i j, (f i j).work ≤ w) :
    (grid f).work ≤ gridTime n w :=
  Meter.tab_bound (fun i => Meter.tab_bound (h i))

/-- Sum an inner product. Per term: two indexed row/entry reads,
one multiplication, one addition, two index increments and loop control.
The finite casts carry no run-time content. -/
def dotUpTo [Semiring α] (x y : Fin n → α) : (k : ℕ) → k ≤ n → Meter α
  | 0, _ => ⟨0,4⟩
  | k+1, h =>
    let a := dotUpTo x y k (Nat.le_of_succ_le h)
    ⟨a.val + x ⟨k,h⟩ * y ⟨k,h⟩,a.work+20⟩

def dot [Semiring α] (n : ℕ) (x y : Fin n → α) : Meter α := dotUpTo x y n le_rfl

theorem dot_up [Semiring α] (x y : Fin n → α) (k : ℕ) (h : k ≤ n) :
    (dotUpTo x y k h).val = ∑ i : Fin k, x (i.castLE h) * y (i.castLE h) := by
  induction k with
  | zero => simp [dotUpTo]
  | succ k ih =>
    rw [dotUpTo,Fin.sum_univ_castSucc]
    exact congrArg (· + x ⟨k,h⟩ * y ⟨k,h⟩) (ih (Nat.le_of_succ_le h))

theorem dot_val [Semiring α] (x y : Fin n → α) :
    (dot n x y).val = ∑ i, x i * y i := dot_up x y n le_rfl

theorem dot_work [Semiring α] (x y : Fin n → α) : (dot n x y).work = 4+20*n := by
  suffices ∀ k h, (dotUpTo x y k h).work = 4+20*k from this n le_rfl
  intro k
  induction k with
  | zero => intro; rfl
  | succ k ih => intro; simp only [dotUpTo,ih]; omega

def product [Semiring α] (A B : Sq n α) : Meter (Sq n α) :=
  grid (fun i j => dot n (A i) (fun t => B t j))

theorem product_val [Semiring α] (A B : Sq n α) : (product A B).val = A * B := by
  ext i j
  simp [product,dot_val,Matrix.mul_apply]

def productTime (n : ℕ) := gridTime n (4+20*n)

theorem product_bound [Semiring α] (A B : Sq n α) :
    (product A B).work ≤ productTime n :=
  grid_bound fun _ _ => (dot_work _ _).le

end Rank2.UniformExtension
