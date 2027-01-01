import FastLDMI.HI.Zip

/-!
# Paths inside a contracted block

The front entrance e of a path has parent a. The only position of the
path that can touch a label at or before a is e, and that label must be
a itself. A subsequent entrance starts at the preceding odd-set exit.
No root or storage representation is needed for these certificates.
-/
namespace FastLDMI.HI
open LDMI Finset
variable {U K : Type} [DecidableEq U] [Field K]

structure Gate (A : Mat U K) (r : U → ℕ) (a e : U) (S : Finset U) : Prop where
  entrance : e ∈ S
  edge : Edge A a e
  limit : ∀ i ∈ S, ∀ j, Edge A j i → r a ≤ r j
  exactHit : ∀ i ∈ S, ∀ j, Edge A j i → r j ≤ r a → j = a ∧ i = e

structure PieceAt (A : Mat U K) (r : U → ℕ) (pre : U → U → Prop) (a e x : U) (S : Finset U) : Prop where
  gate : Gate A r a e S
  step : r a < r x
  body : Piece A r x (S.erase e)
  parent : pre a e

inductive Road (A : Mat U K) (r : U → ℕ) (pre : U → U → Prop) :
    U → U → U → Finset U → Prop where
  | last {a e x S} (h : PieceAt A r pre a e x S) : Road A r pre a e x S
  | more {a e x b y S T} (h : PieceAt A r pre a e x S) (tail : Road A r pre x b y T)
      (dis : Disjoint S T) : Road A r pre a e y (S ∪ T)

variable {A : Mat U K} {r : U → ℕ} {pre : U → U → Prop} {a b e f x y z u v : U}
    {S T L M P Q : Finset U}

theorem Gate.append (s : Gate A r a e S) (t : Gate A r x b T) (lt : r a < r x) :
    Gate A r a e (S ∪ T) := by
  refine ⟨mem_union_left _ s.entrance,s.edge,?_,?_⟩
  · intro i hi j h
    exact (mem_union.mp hi).elim (fun z => s.limit i z j h)
      (fun z => lt.le.trans (t.limit i z j h))
  · intro i hi j h le
    exact (mem_union.mp hi).elim (fun z => s.exactHit i z j h le)
      (fun z => (lt.not_ge ((t.limit i z j h).trans le)).elim)

theorem Gate.link (g : Gate A r x e S) (p : Piece A r x L) (d : Disjoint L S) :
    Link A r x e L (S.erase e) := by
  have off : e ∉ L := disjoint_left.mp d.symm g.entrance
  refine ⟨p,g.edge,g.limit e g.entrance,?_,off,notMem_erase _ _,d.mono_right (erase_subset ..),?_⟩
  · intro i hi h
    exact (g.exactHit _ g.entrance _ h (p.limit _ hi _ off h)).1
  · intro i hi j hj
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    by_contra h
    exact ne (g.exactHit _ mem _ h (p.limit _ hi _ (disjoint_left.mp d.symm mem) h)).2

namespace Road
variable (s : Road A r pre a e x S)
include s

theorem gate : Gate A r a e S := by
  induction s with
  | last h => exact h.gate
  | more h _ _ ih => exact h.gate.append ih h.step

theorem parent : pre a e := by
  cases s with
  | last h | more h _ _ => exact h.parent

theorem late : r a < r x := by
  induction s with
  | last h => exact h.step
  | more h _ _ ih => exact h.step.trans ih

theorem exit : x ∈ S.erase e := by
  induction s with
  | last h => exact h.body.last
  | more h _ d ih =>
    have hx := (mem_erase.mp ih).2
    have he := h.gate.entrance
    exact mem_erase.mpr ⟨by grind,mem_union_right _ hx⟩

theorem append (t : Road A r pre x f y T) (d : Disjoint S T) :
    Road A r pre a e y (S ∪ T) := by
  induction s with
  | last h => exact .more h t d
  | more h _ v ih =>
    rw [union_assoc]
    exact .more h (ih t (disjoint_union_left.mp d).2)
      (disjoint_union_right.mpr ⟨v,(disjoint_union_left.mp d).1⟩)

end Road
end FastLDMI.HI
