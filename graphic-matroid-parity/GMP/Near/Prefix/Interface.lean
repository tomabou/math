import GMP.Near.Union

/-!
# Two witnesses for a list of colored sets

A child may itself be a list. Each call returns no witness, a
single witness certifying the color of every surviving member,
or a pair with distinct colors. Members are zero-based row
indices. In outputs they are shifted by one, reserving zero
for an absent witness.
-/

namespace GMP.Near.Prefix

open GMP.Cluster GMP.Cost GMP.Queries.Digit

abbrev Pair := ℕ × ℕ
abbrev Span := ℕ × ℕ
abbrev Cursor := ℕ × ℕ × ℕ

inductive Describes (color : ℕ → ℕ) (P : ℕ → Prop) : Pair → Prop
  | empty (none : ∀ i, ¬ P i) : Describes color P (0,0)
  | mono {x : ℕ} (first : P x) (all : ∀ i, P i → color i = color x) :
      Describes color P (x+1,0)
  | two {x y : ℕ} (first : P x) (second : P y) (diff : color x ≠ color y) :
      Describes color P (x+1,y+1)

structure Backend (E : Type) where
  same : E × ℕ × ℕ → Run Bool
  get : E × ℕ → Run (E × Pair)
  checkedSame : Expr Bit same
  checkedGet : Checked Bit get

structure World (E : Type) where
  count : ℕ
  member : ℕ → ℕ → Prop
  color : ℕ → ℕ
  valid : E → Prop
  bank : E → ℕ

variable {E : Type}

def World.Known (W : World E) (i : ℕ) := ∃ j < W.count, W.member j i

def World.In (W : World E) (l r i : ℕ) :=
  ∃ j, l ≤ j ∧ j < r ∧ W.member j i

def World.Inside (W : World E) (v : Span) := W.In v.1 v.2

structure Laws (b : Backend E) (W : World E) (C : ℕ) : Prop where
  same : ∀ e, W.valid e → ∀ x y, W.Known x → W.Known y →
    ((b.same (e,x+1,y+1)).1 = true ↔ W.color x = W.color y)
  get : ∀ e, W.valid e → ∀ j, j < W.count →
    let z := b.get (e,j)
    W.valid z.1.1 ∧ Describes W.color (W.member j) z.1.2 ∧
      z.2+W.bank z.1.1 ≤ C+W.bank e

structure Advances (W U : World E) : Prop where
  count : W.count ≤ U.count
  deletion : ∀ j, j < W.count → ∀ i, U.member j i → W.member j i
  merge : ∀ i j, W.color i = W.color j → U.color i = U.color j

def start (v : Span) : Cursor := (v.1,v.1,v.2)

def credit (c : Cursor) := (c.2.2-c.1)+(c.2.2-c.2.1)

/-- In the original interval [a,b), l is the first cursor,
r is the second, and c=(l,r,b). The settled prefix [a,r)
contains no members before l and at most one color. -/
structure Saved (W : World E) (v : Span) (c : Cursor) : Prop where
  bounded : v.2 ≤ W.count
  left : v.1 ≤ c.1
  middle : c.1 ≤ c.2.1
  right : c.2.1 ≤ v.2
  limit : c.2.2 = v.2
  absent : ∀ j, v.1 ≤ j → j < c.1 → ∀ i, ¬ W.member j i
  uniform : ∀ x y, W.In v.1 c.2.1 x → W.In v.1 c.2.1 y → W.color x = W.color y

/-- A nonzero held witness is in the settled prefix. -/
def Holding (W : World E) (v : Span) (c : Cursor) (u : ℕ) :=
  ∀ x, u = x+1 → W.In v.1 c.2.1 x

variable {W U : World E} {v : Span} {c : Cursor} {x y l r j : ℕ}

theorem begin_saved (W : World E) (v : Span) (h : v.1 ≤ v.2) (bound : v.2 ≤ W.count) :
    Saved W v (start v) := by
  refine ⟨bound,le_rfl,le_rfl,h,rfl,?_,?_⟩
  · exact fun _ le lt => (lt.not_ge le).elim
  rintro _ _ ⟨_,le,lt,_⟩
  exact (lt.not_ge le).elim

theorem Advances.inside (h : Advances W U) (le : r ≤ W.count) (m : U.In l r x) :
    W.In l r x := by
  obtain ⟨j,lo,hi,mem⟩ := m
  exact ⟨j,lo,hi,h.deletion j (hi.trans_le le) x mem⟩

theorem Saved.later (s : Saved W v c) (h : Advances W U) : Saved U v c := by
  have bound := s.right.trans s.bounded
  refine ⟨s.bounded.trans h.count,s.left,s.middle,s.right,s.limit,?_,?_⟩
  · exact fun j lo hi i m => s.absent j lo hi i
      (h.deletion j (hi.trans_le (s.middle.trans bound)) i m)
  exact fun i k x y => h.merge _ _ (s.uniform i k (h.inside bound x) (h.inside bound y))

theorem World.In.extend (h : W.In l j x) (le : j ≤ r) : W.In l r x := by
  obtain ⟨k,lo,hi,m⟩ := h
  exact ⟨k,lo,hi.trans_le le,m⟩

theorem World.In.known (h : W.In l r x) (le : r ≤ W.count) : W.Known x := by
  obtain ⟨k,_,hi,m⟩ := h
  exact ⟨k,hi.trans_le le,m⟩

theorem World.In.split (h : W.In l (r+1) x) : W.In l r x ∨ W.member r x := by
  obtain ⟨k,lo,hi,m⟩ := h
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
  · exact .inr m
  exact .inl ⟨k,lo,lt,m⟩

end GMP.Near.Prefix
