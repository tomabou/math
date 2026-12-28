import GMP.Time.Search.CliffUnique

/-!
# An append-only tree of region descriptions
-/

namespace GMP.Search.Canopy

open GMP.Cost GMP.Queries.Digit

/-- Shape, depth and parent, birth and first gate, then the
first child's index. Zero is reserved for absent links. -/
abbrev Row := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × ℕ

def empty : Row := ((0,0),(0,0),(0,0),0)

theorem row_scalar : Scalar Bit Row := by repeat' constructor

structure Tree where
  count : ℕ
  data : ℕ → Row

namespace Tree

def shape (p : Tree) (i : ℕ) := (p.data i).1
def depth (p : Tree) (i : ℕ) := (p.data i).2.1.1
def parent (p : Tree) (i : ℕ) := (p.data i).2.1.2
def birth (p : Tree) (i : ℕ) := (p.data i).2.2.1.1
def gate (p : Tree) (i : ℕ) := (p.data i).2.2.1.2
def base (p : Tree) (i : ℕ) := (p.data i).2.2.2
def node (p : Tree) (i : ℕ) := 0 < i ∧ i < p.count
def leaf (p : Tree) (i : ℕ) := p.node i ∧ p.base i = 0
def child (p : Tree) (i j : ℕ) := 0 < p.base i ∧ p.base i ≤ j ∧ j < p.base i+5

def up (p : Tree) (i : ℕ) : ℕ → ℕ
| 0 => i
| k+1 => p.parent (p.up i k)

def path (p : Tree) (i h : ℕ) := p.up i (2^h)

def Closed (p : Tree) := ∀ i < p.count, p.parent i < p.count

variable {p : Tree} {i j n : ℕ}

theorem up_add (p : Tree) (i a b : ℕ) : p.up i (a+b) = p.up (p.up i a) b := by
  induction b with
  | zero => rfl
  | succ b h => rw [Nat.add_succ,up,h,up]

theorem up_first (p : Tree) (i h : ℕ) : p.up i (h+1) = p.up (p.parent i) h := by
  rw [Nat.add_comm,up_add]; rfl

theorem path_zero (p : Tree) (i : ℕ) : p.path i 0 = p.parent i := rfl

theorem path_succ (p : Tree) (i h : ℕ) :
    p.path i (h+1) = p.path (p.path i h) h := by
  simp only [path,pow_succ,mul_two,up_add]

theorem Closed.up (u : p.Closed) (v : i < p.count) (n : ℕ) : p.up i n < p.count := by
  induction n with
  | zero => exact v
  | succ _ h => exact u _ h

theorem Closed.path (u : p.Closed) (v : i < p.count) (n : ℕ) : p.path i n < p.count :=
  u.up v _

def push (p : Tree) (r : Row) : Tree :=
  ⟨p.count+1,fun i => if i = p.count then r else p.data i⟩

theorem keep {r : Row} (h : i < p.count) : (p.push r).data i = p.data i :=
  ite_eq_right h.ne

theorem added (p : Tree) (r : Row) : (p.push r).data p.count = r := ite_eq_left rfl

theorem push_up {r : Row} (w : p.Closed) (h : i < p.count) (k : ℕ) :
    (p.push r).up i k = p.up i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [up,up,ih]
    exact congrArg (fun z : Row => z.2.1.2) (keep (w.up h k))

theorem push_closed {r : Row} (w : p.Closed) (a : r.2.1.2 < p.count) :
    (p.push r).Closed := by
  intro i h
  change i < p.count+1 at h
  change ((p.push r).data i).2.1.2 < p.count+1
  by_cases e : i = p.count
  · rw [e,added]
    omega
  have u : i < p.count := by omega
  rw [keep u]
  exact Nat.lt_succ_of_lt (w _ u)

end Tree

end GMP.Search.Canopy

