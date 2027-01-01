import FastLDMI.HI.Chain

/-!
# Connecting two disjoint suffixes

Peel the earlier of the two first separating entrances, using the odd
shore on its left. The first-contact condition is needed only on the
odd pieces. Arbitrary edges between the separating entrances are allowed.
When both suffixes have become single odd sets, the unique crossing
between their final exits is forced.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {U K : Type} [DecidableEq U] [Field K] {A : Mat U K} {r : U → ℕ}
    {x y z w u v e f : U} {L P G M Q F : Finset U}

theorem Link.join (h : Link A r x e L P) (left : Chain A r y u P G)
    (right : Chain A r z v Q F) (a : Alt A) (d : Disjoint (L ∪ insert e P) Q)
    (c : Contact A u v (L ∪ G) F) (earlier : r x < r z ∨ Q = F)
    (rest : Unique A (P ∪ Q)) : Unique A ((L ∪ insert e P) ∪ Q) := by
  have sep : Disjoint L Q := (disjoint_union_left.mp d).1
  have eq : (L ∪ insert e P) ∪ Q = L ∪ insert e (P ∪ Q) := by grind
  have out : u ∉ L := disjoint_left.mp h.sep.symm (left.sub left.exit)
  rw [eq]
  refine h.piece.inner.prepend rest h.piece.last h.free ?_ ?_ a h.edge h.only ?_
  · have := h.fresh
    grind
  · exact disjoint_union_right.mpr ⟨h.sep,sep⟩
  · intro i hi j hj
    rcases mem_union.mp hj with hp|hq
    · exact h.silent i hi j hp
    by_cases hg : j ∈ F
    · by_contra edge
      exact out ((c.single _ (mem_union_left _ hi) _ hg edge).1 ▸ hi)
    exact right.earlier h.piece sep (earlier.resolve_right (by grind)) hi hq hg

/-- Comparisons are only needed between exits in different chains. -/
def Apart (r : U → ℕ) (G F : Finset U) := ∀ i ∈ G, ∀ j ∈ F, r i ≠ r j

theorem Apart.left (h : Apart r (L ∪ G) F) : Apart r G F :=
  fun _ hi => h _ (mem_union_right _ hi)

theorem Apart.right (h : Apart r G (M ∪ F)) : Apart r G F :=
  fun _ hi _ hj => h _ hi _ (mem_union_right _ hj)

theorem Contact.right (h : Contact A x y G (M ∪ F)) : Contact A x y G F :=
  ⟨h.edge,fun _ hi _ hj => h.single _ hi _ (mem_union_right _ hj)⟩

private theorem sub_rest (d : Disjoint (L ∪ insert e P) Q) : Disjoint P Q :=
  d.mono_left ((subset_insert _ _).trans subset_union_right)

theorem Chain.join (a : Alt A) (left : Chain A r x u P G) (right : Chain A r z v Q F)
    (d : Disjoint P Q) (c : Contact A u v G F) (sep : Apart r G F) :
    Unique A (P ∪ Q) := by
  induction left generalizing z v Q F with
  | @last u L h =>
    induction right with
    | last z => exact h.inner.forced z.inner h.last z.last d a c.edge c.single
    | more k _ tail ih =>
      have rest := ih (sub_rest d.symm).symm c.right sep.right
      rw [union_comm]
      exact k.join tail (.last h) a d.symm (c.flip a) (.inr rfl) (by rw [union_comm]; exact rest)
  | @more x y u e L P G h lt tail outer =>
    induction right with
    | last z =>
      exact h.join tail (.last z) a d c (.inr rfl)
        (outer (.last z) (sub_rest d) c.left sep.left)
    | @more z w v f M Q F k l right inner =>
      have ne : r x ≠ r z :=
        sep _ (mem_union_left _ h.piece.last) _ (mem_union_left _ k.piece.last)
      rcases lt_or_gt_of_ne ne with first|second
      · exact h.join tail (.more k l right) a d c (.inl first)
          (outer (.more k l right) (sub_rest d) c.left sep.left)
      · have rest := inner (sub_rest d.symm).symm c.right sep.right
        rw [union_comm]
        exact k.join right (.more h lt tail) a d.symm (c.flip a) (.inl second)
          (by rw [union_comm]; exact rest)

end FastLDMI.HI
