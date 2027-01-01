import FastLDMI.HI.Suffix

/-!
# Exposing a new active entrance

F is the suffix starting at the entrance x just being labeled. G is the
route to the opposite contact. We keep the prefix of G through the last
entrance with parent earlier than the parent of x. The rest, together
with F, becomes one odd piece after removing the retained entrance.
A vertex later than x must have a neighbor earlier than its parent.
This is enough to force all separators in the new piece to have low rank.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {U K : Type} [DecidableEq U] [Field K] {A : Mat U K}
    {r : U → ℕ} {pre : U → U → Prop} {a b e f x y z u v i j : U} {S T L M P Q : Finset U}

def Timely (A : Mat U K) (r : U → ℕ) (a x : U) (S : Finset U) :=
  ∀ i ∈ S, r x < r i → ∃ j, Edge A j i ∧ r j < r a

omit [DecidableEq U] in
theorem Timely.mono (h : Timely A r a x S) (s : T ⊆ S) : Timely A r a x T :=
  fun _ hi => h _ (s hi)

omit [DecidableEq U] in
theorem Timely.limit (h : Timely A r a x S) (g : Gate A r b e T) (le : r a ≤ r b)
    (hi : i ∈ T) (hs : i ∈ S) : r i ≤ r x := by
  by_contra! late
  obtain ⟨j,edge,lt⟩ := h _ hs late
  exact lt.not_ge (le.trans (g.limit _ hi _ edge))

structure Turn (A : Mat U K) (r : U → ℕ) (pre : U → U → Prop) (a x u v : U) (S T : Finset U) : Prop where
  alt : Alt A
  injective : Function.Injective r
  base : Road A r pre a x u S
  younger : r a < r x
  after : r v < r x
  timely : Timely A r a x S
  other : Timely A r a x T
  contact : FirstEdge A r S T u v
  split : Disjoint S T

namespace Turn
variable (h : Turn A r pre a x u v S T)
include h

theorem restrict (m : P ⊆ T) : Turn A r pre a x u v S P :=
  ⟨h.alt,h.injective,h.base,h.younger,h.after,h.timely,h.other.mono m,
    h.contact.mono Subset.rfl m,h.split.mono_right m⟩

theorem last (g : Road A r pre b y v T) (lt : r b < r a)
    (gap : ∀ i ∈ T.erase y, ∀ j ∉ T.erase y, Edge A i j → r i ≤ r x) :
    PieceAt A r pre b y x (T ∪ S) := by
  have u := h.base.gate.entrance
  have sep := h.split
  have ne : y ∉ S := disjoint_left.mp sep.symm g.gate.entrance
  have nx : x ∉ T := disjoint_left.mp sep u
  refine ⟨g.gate.append h.base.gate lt,lt.trans h.younger,⟨?_,?_,?_⟩,g.parent⟩
  · exact mem_erase.mpr ⟨by grind,mem_union_right _ u⟩
  · have eq : ((T ∪ S).erase y).erase x = S.erase x ∪ T.erase y := by ext; grind
    rw [eq]
    exact h.contact.join h.alt h.injective h.base.suffix g.suffix
      (sep.mono (erase_subset ..) (erase_subset ..)) (erase_subset ..) (erase_subset ..)
  · intro i hi j hj edge
    obtain ⟨ny,mem⟩ := mem_erase.mp hi
    rcases mem_union.mp mem with t|s
    · exact gap _ (mem_erase.mpr ⟨ny,t⟩) _ (by grind) edge
    · exact h.timely.limit h.base.gate le_rfl s s

theorem fold (g : Road A r pre b y v T) (lt : r b < r a) : Road A r pre b y x (T ∪ S) := by
  induction g with
  | last piece =>
    refine .last (h.last (.last piece) lt ?_)
    exact fun _ hi _ hj e => (piece.body.limit _ hi _ hj e).trans h.after.le
  | @more b y z f v P Q piece tail dis ih =>
    by_cases earlier : r z < r a
    · rw [union_assoc]
      exact .more piece (ih (h.restrict subset_union_right) earlier)
        (disjoint_union_right.mpr ⟨dis,(disjoint_union_left.mp h.split.symm).1⟩)
    · refine .last (h.last (.more piece tail dis) lt ?_)
      intro i hi j hj edge
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      rcases mem_union.mp mem with p|q
      · exact (piece.body.limit _ (mem_erase.mpr ⟨ne,p⟩) _ (by grind) edge).trans
          (tail.late.trans h.after).le
      · exact h.other.limit tail.gate (le_of_not_gt earlier) q (mem_union_right _ q)

end Turn
end FastLDMI.HI
