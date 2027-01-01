import FastLDMI.Labels.Indexing

/-! Input and output representations in a fixed supplied layout. -/

namespace FastLDMI.Labels
open LDMI Finset
open scoped symmDiff

variable {K : Type} {V X Y : Type*} {n x y : ℕ}

namespace Indexing

variable (e : Indexing n x y V X Y)

/-- A cellwise relation on an existing array input. It specifies both twist
masks by their membership bits in the same tagged order as the matrices. -/
def Stores (J : IntegerInput V X Y K) (A : FastLDMI.IntegerInput n x y K) : Prop :=
  (∀ i j, A.left i j = J.left (e.left i) (e.left j)) ∧
  (∀ i, i ∈ A.tl ↔ e.left i ∈ J.tl) ∧
  (∀ i j, A.right i j = J.right (e.right i) (e.right j)) ∧
  (∀ i, i ∈ A.tr ↔ e.right i ∈ J.tr) ∧
  (∀ i, A.w i = J.w (e.pub i))

theorem stores_iff (J : IntegerInput V X Y K) (A : FastLDMI.IntegerInput n x y K) :
    e.Stores J A ↔ A = e.encode J := by
  cases A
  simp only [Stores, encode, LDMI.Input.mk.injEq, funext_iff, Finset.ext_iff,
    mem_map_equiv, Equiv.symm_symm]

/-- Reading the three masks at a given position agrees with membership
of the corresponding label in each set. -/
def Names (u : Witness n x y) (v : Triple V X Y) : Prop :=
  (∀ i, i ∈ u.1 ↔ e.pub i ∈ v.1) ∧
  (∀ i, i ∈ u.2.1 ↔ e.fst i ∈ v.2.1) ∧
  (∀ i, i ∈ u.2.2 ↔ e.snd i ∈ v.2.2)

private theorem bits {U Z : Type*} (a : U ≃ Z) (s : Finset U) (t : Finset Z) :
    (∀ i, i ∈ s ↔ a i ∈ t) ↔ a.finsetCongr s = t := by
  rw [Equiv.finsetCongr_apply, Finset.ext_iff]
  exact a.forall_congr fun i => by rw [mem_map_equiv, a.symm_apply_apply]

theorem names_iff (u : Witness n x y) (v : Triple V X Y) :
    e.Names u v ↔ e.witness u = v := by
  rw [Names, bits, bits, bits]
  rw [Prod.ext_iff, Prod.ext_iff]
  rfl

theorem answer_some (u : Witness n x y) :
    e.answer (some u) = some (e.witness u) := rfl

theorem answer_none : e.answer none = none := rfl

end Indexing

end FastLDMI.Labels
