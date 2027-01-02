import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Find
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Directed cycles and the minimum support of an odd permutation

The entry `G i j` records the arc from `i` to `j`. A nontrivial cycle of
a permutation is a simple directed cycle exactly when every moved point
follows an arc. Fixed points cost zero and need no loops in the input.

We use `n + 1` for the minimum of an empty family of cycle lengths. All
lengths of interest are at most `n`. The definition of `shortestLength`
is a mathematical specification. The algorithm computes it separately.
-/

set_option autoImplicit false

namespace SEDC
open Equiv Equiv.Perm

abbrev Graph (n : ℕ) := Fin n → Fin n → Bool

variable {n : ℕ} {G H : Graph n} {σ τ : Perm (Fin n)}

/-- The moved points follow arcs of the graph. -/
def Allowed (G : Graph n) (σ : Perm (Fin n)) : Prop :=
  ∀ i, σ i ≠ i → G i (σ i) = true

/-- A simple directed cycle of positive even length, up to rotation.
`IsCycle` requires a nonempty support forming one orbit. -/
def EvenCycle (G : Graph n) (σ : Perm (Fin n)) : Prop :=
  σ.IsCycle ∧ Even σ.support.card ∧ Allowed G σ

/-- A permutation contributing to the odd sum. -/
def OddTerm (G : Graph n) (σ : Perm (Fin n)) : Prop :=
  σ.sign = -1 ∧ Allowed G σ

/-- The adjacency matrix of the moved arcs of a permutation. -/
def cycleEdges (σ : Perm (Fin n)) : Graph n :=
  fun i j => decide (σ i ≠ i ∧ σ i = j)

@[simp] theorem cycleEdges_iff {i j : Fin n} :
    cycleEdges σ i j = true ↔ σ i ≠ i ∧ σ i = j := by
  simp [cycleEdges]

theorem cycleEdges_injective : Function.Injective (cycleEdges (n := n)) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  by_cases hs : σ i = i
  · by_cases ht : τ i = i
    · exact hs.trans ht.symm
    have he : cycleEdges τ i (τ i) = true := cycleEdges_iff.mpr ⟨ht, rfl⟩
    rw [← h] at he
    exact (cycleEdges_iff.mp he).2
  have he : cycleEdges σ i (σ i) = true := cycleEdges_iff.mpr ⟨hs, rfl⟩
  rw [h] at he
  exact (cycleEdges_iff.mp he).2.symm

theorem Allowed.mono (h : Allowed G σ)
    (sub : ∀ i j, G i j = true → H i j = true) : Allowed H σ :=
  fun i hi => sub i _ (h i hi)

theorem EvenCycle.mono (h : EvenCycle G σ)
    (sub : ∀ i j, G i j = true → H i j = true) : EvenCycle H σ :=
  ⟨h.1, h.2.1, h.2.2.mono sub⟩

theorem support_card_le (σ : Perm (Fin n)) : σ.support.card ≤ n := by
  simpa using Finset.card_le_univ σ.support

theorem EvenCycle.bounds (h : EvenCycle G σ) :
    2 ≤ σ.support.card ∧ σ.support.card ≤ n :=
  ⟨h.1.two_le_card_support, support_card_le σ⟩

theorem EvenCycle.oddTerm (h : EvenCycle G σ) : OddTerm G σ := by
  refine ⟨?_, h.2.2⟩
  rw [h.1.sign, h.2.1.neg_one_pow]

theorem Allowed.factor (h : Allowed G σ) (hc : τ ∈ σ.cycleFactorsFinset) :
    Allowed G τ := by
  intro i hi
  rw [(mem_cycleFactorsFinset_iff.mp hc).2 i (mem_support.mpr hi)]
  exact h i (mem_support.mp (mem_cycleFactorsFinset_support_le hc (mem_support.mpr hi)))

/-- Multiplying the signs of the disjoint cycles is legitimate over the
integers even when the polynomial encoding uses characteristic two. -/
theorem sign_eq_prod_factors (σ : Perm (Fin n)) :
    σ.sign = ∏ τ ∈ σ.cycleFactorsFinset, τ.sign := by
  calc
    σ.sign = sign (σ.cycleFactorsFinset.noncommProd id
        (cycleFactorsFinset_mem_commute σ)) := by rw [cycleFactorsFinset_noncommProd]
    _ = _ := by simp only [Finset.map_noncommProd, Finset.noncommProd_eq_prod, id_eq]

/-- At least one cycle of every odd permutation has even length. -/
theorem OddTerm.exists_factor (h : OddTerm G σ) :
    ∃ τ ∈ σ.cycleFactorsFinset, EvenCycle G τ := by
  have hs : (∏ τ ∈ σ.cycleFactorsFinset, τ.sign) ≠ 1 := by
    rw [← sign_eq_prod_factors, h.1]
    decide
  obtain ⟨τ, ht, hn⟩ := Finset.exists_ne_one_of_prod_ne_one hs
  have hc := (mem_cycleFactorsFinset_iff.mp ht).1
  refine ⟨τ, ht, hc, ?_, h.2.factor ht⟩
  have he := (Int.units_eq_one_or τ.sign).resolve_left hn
  rw [hc.sign, neg_inj] at he
  exact (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp he

private theorem exists_length (G : Graph n) :
    ∃ k : ℕ, k = n + 1 ∨ ∃ σ, EvenCycle G σ ∧ σ.support.card = k :=
  ⟨n + 1, Or.inl rfl⟩

open scoped Classical in
/-- The shortest even simple directed cycle length. The value `n + 1` means
there is no such cycle. -/
noncomputable def shortestLength (G : Graph n) : ℕ :=
  Nat.find (exists_length G)

theorem shortestLength_le_sentinel (G : Graph n) : shortestLength G ≤ n + 1 := by
  classical
  exact Nat.find_min' (exists_length G) (Or.inl rfl)

theorem shortestLength_le (h : EvenCycle G σ) : shortestLength G ≤ σ.support.card := by
  classical
  exact Nat.find_min' (exists_length G) (Or.inr ⟨σ, h, rfl⟩)

theorem exists_shortestCycle (h : shortestLength G < n + 1) :
    ∃ σ, EvenCycle G σ ∧ σ.support.card = shortestLength G := by
  classical
  exact (Nat.find_spec (exists_length G)).resolve_left (ne_of_lt h)

theorem shortestLength_le_oddTerm (h : OddTerm G σ) : shortestLength G ≤ σ.support.card := by
  obtain ⟨τ, ht, hc⟩ := h.exists_factor
  exact (shortestLength_le hc).trans (Finset.card_le_card (mem_cycleFactorsFinset_support_le ht))

theorem shortestLength_lt_iff (G : Graph n) :
    shortestLength G < n + 1 ↔ ∃ σ, EvenCycle G σ := by
  constructor
  · intro h
    obtain ⟨σ, hc, _⟩ := exists_shortestCycle h
    exact ⟨σ, hc⟩
  · rintro ⟨σ, hc⟩
    exact Nat.lt_succ_of_le ((shortestLength_le hc).trans hc.bounds.2)

theorem shortestLength_eq_sentinel_iff (G : Graph n) :
    shortestLength G = n + 1 ↔ ¬∃ σ, EvenCycle G σ := by
  rw [← shortestLength_lt_iff, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm (shortestLength_le_sentinel _) h⟩

theorem shortestLength_antitone (sub : ∀ i j, G i j = true → H i j = true) :
    shortestLength H ≤ shortestLength G := by
  rcases (shortestLength_le_sentinel G).eq_or_lt with h | h
  · rw [h]
    exact shortestLength_le_sentinel H
  obtain ⟨σ, hc, he⟩ := exists_shortestCycle h
  exact (shortestLength_le (hc.mono sub)).trans he.le

end SEDC
