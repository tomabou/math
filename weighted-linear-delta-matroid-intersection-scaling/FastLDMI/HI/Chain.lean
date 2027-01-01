import FastLDMI.HI.Rigid

/-!
# Odd pieces and their separating entrances

The proof object is deliberately independent of the forest representation.
Its only ordering assumption concerns neighbors outside an odd piece. Thus
a retired point can have any rank if its whole row is confined to that piece.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {U K : Type} [DecidableEq U] [Field K]

structure Piece (A : Mat U K) (r : U → ℕ) (x : U) (L : Finset U) : Prop where
  last : x ∈ L
  inner : Unique A (L.erase x)
  limit : ∀ i ∈ L, ∀ j ∉ L, Edge A i j → r i ≤ r x

/-- A separator connects one odd piece to the rest of the chain. -/
structure Link (A : Mat U K) (r : U → ℕ) (x e : U) (L P : Finset U) : Prop where
  piece : Piece A r x L
  edge : Edge A x e
  early : ∀ i, Edge A i e → r x ≤ r i
  only : ∀ i ∈ L, Edge A i e → i = x
  free : e ∉ L
  fresh : e ∉ P
  sep : Disjoint L P
  silent : ∀ i ∈ L, ∀ j ∈ P, A i j = 0

/-- P records the entire suffix, G records its odd pieces without the
separating entrances. The head and final exits are part of the indices. -/
inductive Chain (A : Mat U K) (r : U → ℕ) :
    U → U → Finset U → Finset U → Prop where
  | last {x L} (h : Piece A r x L) : Chain A r x x L L
  | more {x y z e L P G} (h : Link A r x e L P) (lt : r x < r y)
      (tail : Chain A r y z P G) : Chain A r x z (L ∪ insert e P) (L ∪ G)

variable {A : Mat U K} {r : U → ℕ} {x y z i j e : U} {L P G Q F : Finset U}

theorem Piece.point (A : Mat U K) (r : U → ℕ) (x : U) : Piece A r x {x} := by
  refine ⟨mem_singleton_self _,by simpa using (Unique.empty A),?_⟩
  intro i hi
  rw [mem_singleton.mp hi]
  exact fun _ _ _ => le_rfl

namespace Chain

variable (h : Chain A r x z P G)
include h

theorem head : x ∈ G := by
  cases h with
  | last a => exact a.last
  | more a _ _ => exact mem_union_left _ a.piece.last

theorem exit : z ∈ G := by
  induction h with
  | last a => exact a.last
  | more _ _ _ ih => exact mem_union_right _ ih

theorem sub : G ⊆ P := by
  induction h with
  | last => exact Subset.rfl
  | more _ _ _ ih => exact union_subset_union (Subset.rfl) (ih.trans (subset_insert ..))

theorem ordered : r x ≤ r z := by
  induction h with
  | last => exact le_rfl
  | more _ lt _ ih => exact lt.le.trans ih

theorem lower (hi : i ∈ P) (sg : i ∉ G) (edge : Edge A j i) : r x ≤ r j := by
  induction h with
  | last => contradiction
  | @more x y z e L P G a lt _ ih =>
    have hn : i ∉ L := fun q => sg (mem_union_left _ q)
    rcases mem_insert.mp ((mem_union.mp hi).resolve_left hn) with rfl|q
    · exact a.early _ edge
    · exact lt.le.trans (ih q (fun u => sg (mem_union_right _ u)))

theorem earlier (piece : Piece A r y L) (dis : Disjoint L P) (lt : r y < r x)
    (hi : i ∈ L) (hj : j ∈ P) (hn : j ∉ G) : A i j = 0 := by
  by_contra hit
  exact lt.not_ge ((h.lower hj hn hit).trans (piece.limit _ hi _ (disjoint_left.mp dis.symm hj) hit))

end Chain

/-- A first cross contact of two suffixes identifies the two final exits. -/
structure Contact (A : Mat U K) (x y : U) (G F : Finset U) : Prop where
  edge : Edge A x y
  single : ∀ i ∈ G, ∀ j ∈ F, Edge A i j → i = x ∧ j = y

omit [DecidableEq U] in
theorem Contact.flip (a : Alt A) (h : Contact A x y G F) : Contact A y x F G :=
  ⟨a.flip h.edge,fun _ hi _ hj e => (h.single _ hj _ hi (a.flip e)).symm⟩

theorem Contact.left (h : Contact A x y (L ∪ G) F) : Contact A x y G F :=
  ⟨h.edge,fun _ hi => h.single _ (mem_union_right _ hi)⟩

end FastLDMI.HI
