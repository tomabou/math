import GMP.Structures.Auto
import GMP.Queries.Digit.Walk

/-!
# Compressed traversal of four marked history paths
-/

namespace GMP.Search.Cliff

open GMP.Cost GMP.Queries.Digit

/-- The number of marks and the first mark on a path at a node.
The sentinel above the root has score five. -/
abbrev Score := ℕ × ℕ

abbrev Zone := Bool × ℕ × ℕ
abbrev Log := Array Zone

/-- Each step of the upward traversal is indexed by its distance
from the marked leaf. After the root the traversal remains at zero. -/
structure Strip where
  columns : ℕ
  owner : ℕ
  length : ℕ
  node : ℕ → ℕ
  score : ℕ → Score
  columns_pos : 0 < columns
  cap : length < 2^columns
  last : ∀ t, node t = 0 ↔ length ≤ t
  off : ∀ t, length ≤ t → score t = (5,4)
  active : ∀ t, t < length → 1 ≤ (score t).1 ∧ (score t).1 ≤ 4
  mono : ∀ t u, t ≤ u → (score t).1 ≤ (score u).1
  stable : ∀ t u, t ≤ u → (score t).1 = (score u).1 → (score t).2 = (score u).2

namespace Strip

def selected (p : Strip) (i : ℕ) := (p.score i).2 = p.owner

def band (p : Strip) (i h : ℕ) : Zone := (false,p.node i,h)
def fork (p : Strip) (i : ℕ) : Zone := (true,p.node i,0)

def only (p : Strip) (i : ℕ) (z : Zone) : List Zone :=
  if (p.score i).2 = p.owner then [z] else []

theorem zero (p : Strip) {i : ℕ} (e : p.node i = 0) (n : ℕ) : p.node (i+n) = 0 :=
  (p.last _).mpr (((p.last _).mp e).trans (Nat.le_add_right ..))

theorem equal_tail (p : Strip) {i j : ℕ} (h : i ≤ j)
    (e : (p.score i).1 = (p.score j).1) : p.score i = p.score j :=
  Prod.ext e (p.stable _ _ h e)

theorem fixed (p : Strip) {i j t : ℕ} (a : i ≤ t) (b : t ≤ j)
    (h : (p.score i).1 = (p.score j).1) : p.score i = p.score t :=
  p.equal_tail a (le_antisymm (p.mono _ _ a) ((p.mono _ _ b).trans h.ge))

theorem valid (p : Strip) {i : ℕ} : p.node i ≠ 0 ↔ i < p.length := by
  rw [Ne,p.last,not_le]

/-- Every power-of-two zone stays on a constant set of marks.
A branch zone is one upward step on which this set grows. -/
inductive Trail (p : Strip) : ℕ → List Zone → ℕ → Prop
| nil (i) : Trail p i [] i
| span {i h} (cap : h < p.columns) (before : i + 2^h < p.length)
    (same : (p.score i).1 = (p.score (i+2^h)).1) :
    Trail p i (p.only i (p.band i h)) (i+2^h)
| branch {i} (before : i+1 < p.length)
    (diff : (p.score i).1 < (p.score (i+1)).1) :
    Trail p i (p.only (i+1) (p.fork (i+1))) (i+1)
| finish {i} (endAt : p.length ≤ i+1) : Trail p i [] (i+1)
| concat {i j k l r} (x : Trail p i l j) (y : Trail p j r k) :
    Trail p i (l ++ r) k

end Strip

end GMP.Search.Cliff

