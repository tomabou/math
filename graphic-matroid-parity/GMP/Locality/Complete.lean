import GMP.Locality.Joining

/-! Completing a partially specified collection of edge records. -/

namespace GMP.Execution.Locality.Joining

open Finset

variable {E V : Type} [DecidableEq E]

/-- A position labelled false holds the first endpoint. -/
def Holds (I : Finset (E × Bool)) (e f : E → V × V) : Prop :=
  ∀ i, ((i, false) ∈ I → (e i).1 = (f i).1) ∧
       ((i, true) ∈ I → (e i).2 = (f i).2)

def fixed (I : Finset (E × Bool)) (S : Finset E) : Finset E :=
  S.filter fun i => (i, false) ∈ I ∧ (i, true) ∈ I

variable {I : Finset (E × Bool)} {e f g : E → V × V} {S U : Finset E} {i : E}

@[simp] theorem mem_fixed :
    i ∈ fixed I S ↔ i ∈ S ∧ (i, false) ∈ I ∧ (i, true) ∈ I := mem_filter

omit [DecidableEq E] in
theorem Holds.trans (h : Holds I e f) (k : Holds I f g) : Holds I e g :=
  fun i => ⟨fun p => ((h i).1 p).trans ((k i).1 p),
            fun p => ((h i).2 p).trans ((k i).2 p)⟩

theorem Holds.fixed_eq (h : Holds I e f) (hi : i ∈ fixed I S) : e i = f i := by
  obtain ⟨_, h₁, h₂⟩ := mem_fixed.mp hi
  exact Prod.ext ((h i).1 h₁) ((h i).2 h₂)

variable [DecidableEq V] [Fintype V]

private theorem extend_free (h : Forest e U) (fresh : i ∉ U)
    (room : U.card + 1 < Fintype.card V)
    (free : ¬ ((i, false) ∈ I ∧ (i, true) ∈ I)) :
    ∃ f, Holds I e f ∧ Forest f (insert i U) := by
  by_cases left : (i, false) ∈ I
  · have right : (i, true) ∉ I := fun a => free ⟨left, a⟩
    obtain ⟨y, good, _⟩ := extend h fresh room (e i).1
    refine ⟨_, ?_, good⟩
    intro j
    by_cases eq : j = i
    · subst j
      simp [right]
    · simp [Function.update_of_ne eq]
  · obtain ⟨y, _, good⟩ := extend h fresh room (e i).2
    refine ⟨_, ?_, good⟩
    intro j
    by_cases eq : j = i
    · subst j
      simp [left]
    · simp [Function.update_of_ne eq]

/-- For fewer edges than vertices, the completely specified edges
are the only obstruction to forest completion. -/
theorem complete_fixed (room : S.card < Fintype.card V) (h : Forest e (fixed I S)) :
    ∃ f, Holds I e f ∧ Forest f S := by
  suffices ∀ (fuel : ℕ) (U : Finset E) (g : E → V × V),
      U ⊆ S → fixed I S ⊆ U → Forest g U → S.card ≤ U.card + fuel →
      ∃ f, Holds I g f ∧ Forest f S by
    exact this S.card (fixed I S) e (filter_subset _ _) (fun _ p => p)
      h (Nat.le_add_left _ _)
  intro fuel
  induction fuel with
  | zero =>
    intro U g sub _ good size
    have eq : U = S := eq_of_subset_of_card_le sub (by simpa using size)
    subst U
    exact ⟨g, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, good⟩
  | succ fuel ih =>
    intro U g sub fix good size
    by_cases done : S ⊆ U
    · have eq : S = U := Finset.Subset.antisymm done sub
      exact ⟨g, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, by rwa [eq]⟩
    obtain ⟨j, js, ju⟩ := Finset.not_subset.mp done
    have more : insert j U ⊆ S := insert_subset js sub
    have small := card_le_card more
    rw [card_insert_of_notMem ju] at small
    have free : ¬ ((j, false) ∈ I ∧ (j, true) ∈ I) :=
      fun a => ju (fix (mem_fixed.mpr ⟨js, a⟩))
    obtain ⟨g', hg, hg'⟩ := extend_free good ju (lt_of_le_of_lt small room) free
    have fewer : S.card ≤ (insert j U).card + fuel := by
      rw [card_insert_of_notMem ju]
      omega
    obtain ⟨f, hold, forest⟩ :=
      ih _ g' more (fun _ a => mem_insert_of_mem (fix a)) hg' fewer
    exact ⟨f, hg.trans hold, forest⟩

end GMP.Execution.Locality.Joining
