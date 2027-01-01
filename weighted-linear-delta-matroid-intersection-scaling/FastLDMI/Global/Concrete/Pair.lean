import FastLDMI.Arms.TF.Leaf

/-! # The two-address leaf on an arbitrary stored ordering -/

open Finset LDMI
namespace FastLDMI.Arms.TF.Stored
open Dag Polar
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K]
    {A : Site V K} {E : Engine V K} {n : ℕ} {l r : List V}

/-- Read a packed pair of distinct addresses, compare the first with
the pivot and create the leaf closure. -/
inductive Pair (A : Site V K) : List V → Engine V K → ℕ → Prop
  | read (i j : V) : Pair A [i,j] (leaf A (if i = A.pivot then j else i))
      (steps [.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.write,.write,.write])

omit [Field K] in
theorem address {i j : V} (z : [i,j].toFinset = A.zone)
    (d : [i,j].Nodup) :
    (if i = A.pivot then j else i) ∈ A.zone ∧
    (if i = A.pivot then j else i) ≠ A.pivot := by
  rw [← z]
  have t : i ≠ j := by simpa using d
  split
  next h => simp [← h,t.symm]
  next h => simp [h]

omit [Field K] in
theorem swap {i j : V} (z : [i,j].toFinset = A.zone)
    (d : [i,j].Nodup) (a : A.pivot ∈ A.zone)
    {k : V} (h : k ∈ A.zone) (v : k ≠ A.pivot) :
    (if i = A.pivot then j else i) = k := by
  rw [← z] at a h
  simp at a h
  have t : i ≠ j := by simpa using d
  split <;> grind

theorem transfer (d : l.Nodup) (z : l.toFinset = A.zone) (a : A.pivot ∈ A.zone)
    (f : r.Nodup) (w : r.toFinset = A.zone) (p : Pair A l E n) :
    Pair A r E n := by
  cases p with
  | read i j =>
    have t : r.length = 2 := by
      rw [← List.toFinset_card_of_nodup f,w,← z,List.toFinset_card_of_nodup d]
      rfl
    obtain ⟨k,h,rfl⟩ := List.length_eq_two.mp t
    obtain ⟨e,b⟩ := address z d
    rw [← swap w f a e b]
    exact .read _ _

/-- In particular the logical `Finset.toList` used in the relation
can be replaced by the actual listed addresses, with the same time.
This eliminates any choice of ordering at a leaf. -/
theorem tiny_iff (a : A.pivot ∈ A.zone) (d : l.Nodup) (z : l.toFinset = A.zone) :
    Tiny A E n ↔ Pair A l E n := by
  have q : Tiny A E n ↔ Pair A A.zone.toList E n := by
    constructor
    · rintro ⟨v⟩
      rw [v]
      exact .read _ _
    intro y
    generalize e : A.zone.toList = r at y
    cases y
    exact .read e
  rw [q]
  exact ⟨transfer (nodup_toList _) (toList_toFinset _) a d z,
    transfer d z a (nodup_toList _) (toList_toFinset _)⟩

end
end FastLDMI.Arms.TF.Stored
