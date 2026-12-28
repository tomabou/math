import GMP.Near.Interface
import GMP.Near.Fixed.Compile
import GMP.Greedy.Find

/-!
# Search in a union graph with deletions and merging colors

There can be several numerical indices on the same graph. A call
specifies a zero-based index, a one-based vertex and a stable color
reference. Reference zero means no exclusion. A successful answer
is one plus a row index. Zero means failure.

Local lists at a vertex are searched by a checked callback. Its
work is charged against a separate account for the list data.
-/

namespace GMP.Near.Union

open GMP.Cluster GMP.Cost GMP.Queries.Digit

abbrev Call := ℕ × ℕ × ℕ
abbrev Cache := Array ℕ

structure Backend (E : Type) where
  same : E × ℕ × ℕ → Run Bool
  visit : E × Call → Run (E × ℕ)
  checkedSame : Expr Bit same
  checkedVisit : Checked Bit visit

structure Shape (g : Graph) (h : ℕ) (rank : ℕ → ℕ) : Prop where
  target : ∀ u, Valid (count g) u → ∀ v, arc g u v → Valid (count g) v
  height : ∀ u, Valid (count g) u → rank u ≤ h
  descend : ∀ u, Valid (count g) u → ∀ v, arc g u v → rank v < rank u

structure World (E : Type) where
  g : Graph
  copies : ℕ
  references : ℕ
  h : ℕ
  rank : ℕ → ℕ
  shape : Shape g h rank
  live : ℕ → ℕ → ℕ → Prop
  color : ℕ → ℕ
  key : ℕ → ℕ
  valid : E → Prop
  bank : E → ℕ

def Result (P : ℕ → Prop) (r : ℕ) :=
  if r = 0 then ∀ i, ¬ P i else P (r-1)

variable {E : Type}

def World.Legal (W : World E) (c : Call) :=
  c.1 < W.copies ∧ Valid (count W.g) c.2.1 ∧ c.2.2 ≤ W.references

def World.selected (W : World E) (l u i : ℕ) :=
  member W.g u i ∧ W.live l u i

def World.Inside (W : World E) (l u i : ℕ) :=
  u ≠ 0 ∧ ∃ v, reaches W.g u v ∧ W.selected l v i

def World.allowed (W : World E) (d i : ℕ) := d = 0 ∨ W.color i ≠ W.key d

def World.At (W : World E) (c : Call) (i : ℕ) :=
  W.selected c.1 c.2.1 i ∧ W.allowed c.2.2 i

def World.Wants (W : World E) (l d u i : ℕ) :=
  W.Inside l u i ∧ W.allowed d i

def World.Answer (W : World E) (c : Call) (r : ℕ) := Result (W.Wants c.1 c.2.2 c.2.1) r

structure Laws (b : Backend E) (W : World E) (C : ℕ) : Prop where
  same : ∀ e, W.valid e → ∀ d t, d ≤ W.references → t ≤ W.references →
    0 < d → 0 < t → ((b.same (e,d,t)).1 = true ↔ W.key d = W.key t)
  find : ∀ e, W.valid e → ∀ c, W.Legal c →
    let a := b.visit (e,c)
    W.valid a.1.1 ∧ Result (W.At c) a.1.2 ∧ a.2 + W.bank a.1.1 ≤ C + W.bank e

structure Advances (W U : World E) : Prop where
  graph : U.g = W.g
  copies : U.copies = W.copies
  references : W.references ≤ U.references
  deletion : ∀ l u i, U.live l u i → W.live l u i
  merge : ∀ i d, d ≤ W.references → W.color i = W.key d → U.color i = U.key d

theorem shape_of_layout {g : Graph} {M h t : ℕ} (a : Near.Layout g M h t) :
    ∃ rank, Shape g h rank := by
  obtain ⟨d,high,down⟩ := a.height
  exact ⟨d,fun u hu v edge => (a.targets u hu v edge).1,high,down⟩

variable {W U : World E} {l u d i : ℕ}

theorem Advances.inside (a : Advances W U) (h : U.Inside l u i) : W.Inside l u i := by
  obtain ⟨pos,v,path,member,alive⟩ := h
  rw [a.graph] at path member
  exact ⟨pos,v,path,member,a.deletion _ _ _ alive⟩

theorem World.fork (W : World E) (l d : ℕ) (hu : u ≠ 0) (i : ℕ) :
    W.Wants l d u i ↔ W.At (l,u,d) i ∨
      W.Wants l d (children W.g u).1 i ∨ W.Wants l d (children W.g u).2 i := by
  constructor
  · rintro ⟨⟨_,v,path,ok⟩,allow⟩
    rcases Relation.ReflTransGen.cases_head path with rfl|⟨w,⟨nw,eq⟩,walk⟩
    · exact .inl ⟨ok,allow⟩
    rcases eq with rfl|rfl
    · exact .inr (.inl ⟨⟨nw,v,walk,ok⟩,allow⟩)
    exact .inr (.inr ⟨⟨nw,v,walk,ok⟩,allow⟩)
  rintro (⟨ok,allow⟩|⟨⟨pos,v,path,ok⟩,allow⟩|⟨⟨pos,v,path,ok⟩,allow⟩)
  · exact ⟨⟨hu,u,.refl,ok⟩,allow⟩
  · exact ⟨⟨hu,v,.head ⟨pos,.inl rfl⟩ path,ok⟩,allow⟩
  exact ⟨⟨hu,v,.head ⟨pos,.inr rfl⟩ path,ok⟩,allow⟩

end GMP.Near.Union
