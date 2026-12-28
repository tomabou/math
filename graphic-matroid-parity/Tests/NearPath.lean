import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace GMP.NearCapacity

/-- Number the pairs of one group from zero. Their spoke indices are
i and i+1. Nonadjacent positions give at most k+1 pairs. A gain over
the k odd positions forces every one of the 2k+1 positions to flip. -/
theorem path {k : ℕ} {S : Finset ℕ}
    (last : ∀ i ∈ S, i ≤ 2*k) (apart : ∀ i ∈ S, i+1 ∉ S) :
    S.card ≤ k+1 ∧ (k < S.card → ∀ i ≤ 2*k, i ∈ S ↔ i % 2 = 0) := by
  have dis : Disjoint S (S.image Nat.succ) := Finset.disjoint_left.mpr (by
    intro j hj hit
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hit
    exact apart i hi hj)
  have sub : S ∪ S.image Nat.succ ⊆ Finset.range (2*k+2) := by
    intro j hj
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp hj with hj | hj
    · have := last j hj
      omega
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have := last i hi
      omega
  have inj : Function.Injective Nat.succ := fun _ _ h => Nat.succ.inj h
  have count : (S ∪ S.image Nat.succ).card = 2*S.card := by
    rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ inj]
    omega
  constructor
  · have h := Finset.card_le_card sub
    rw [count, Finset.card_range] at h
    omega
  intro gain
  have full := Finset.eq_of_subset_of_card_le sub (by
    rw [count, Finset.card_range]
    omega)
  have covered (j : ℕ) (hj : j ≤ 2*k) : j ∈ S ∪ S.image Nat.succ := by
    rw [full, Finset.mem_range]
    omega
  intro i
  induction i with
  | zero =>
    intro h
    have first : 0 ∈ S := by
      rcases Finset.mem_union.mp (covered 0 h) with hit | hit
      · exact hit
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hit
      omega
    simp [first]
  | succ i ih =>
    intro hi
    have step : i.succ ∈ S ↔ i ∉ S := by
      refine ⟨fun nh old => apart i old nh, ?_⟩
      intro missing
      rcases Finset.mem_union.mp (covered i.succ hi) with hit | hit
      · exact hit
      obtain ⟨j, hj, e⟩ := Finset.mem_image.mp hit
      exact (missing (Nat.succ.inj e ▸ hj)).elim
    rw [step, ih (by omega)]
    omega


open scoped symmDiff

/-- Suppose some groups already have full size. Every other group
uses the odd positions in our zero-based numbering. The two padding
sets share a spoke within their own group, so at most one padding pair
may be present. Any feasible improvement changing at most 2k+1 labels
finishes a single group, changes every label there, and preserves the
padding choice and all other groups. The hypotheses describe a product
of matching problems, independently of its realization by a star. -/
theorem one_group {k : ℕ} (groups : Finset ℕ) (J I : ℕ → Finset ℕ)
    (P Q : Finset ℕ) (done : P.card = 1) (pad : Q.card ≤ 1)
    (old : ∀ g ∈ groups, (J g).card = k+1 ∨
      (J g).card = k ∧ ∀ i ≤ 2*k, i ∈ J g ↔ i % 2 = 1)
    (last : ∀ g ∈ groups, ∀ i ∈ I g, i ≤ 2*k)
    (apart : ∀ g ∈ groups, ∀ i ∈ I g, i+1 ∉ I g)
    (gain : P.card + ∑ g ∈ groups, (J g).card < Q.card + ∑ g ∈ groups, (I g).card)
    (short : (P ∆ Q).card + ∑ g ∈ groups, (J g ∆ I g).card ≤ 2*k+1) :
    ∃ g ∈ groups, (J g).card = k ∧ (I g).card = k+1 ∧
      (J g ∆ I g).card = 2*k+1 ∧ P = Q ∧
      ∀ z ∈ groups, z ≠ g → J z = I z := by
  obtain ⟨g, hg, bigger⟩ : ∃ g ∈ groups, (J g).card < (I g).card := by
    by_contra h
    have weak : ∀ g ∈ groups, (I g).card ≤ (J g).card := by
      intro g hg
      exact Nat.le_of_not_gt (fun gt => h ⟨g,hg,gt⟩)
    have := Finset.sum_le_sum weak
    omega
  obtain ⟨top,forced⟩ := path (last g hg) (apart g hg)
  obtain ⟨size,start⟩ := (old g hg).resolve_left (by omega)
  have flip : Finset.range (2*k+1) ⊆ J g ∆ I g := by
    intro i hi
    replace hi := Finset.mem_range.mp hi
    have within : i ≤ 2*k := by omega
    rw [Finset.mem_symmDiff, start i within, forced (by omega) i within]
    omega
  let cost (z : ℕ) := (J z ∆ I z).card
  have large : 2*k+1 ≤ cost g := by
    simpa [cost] using Finset.card_le_card flip
  change (P ∆ Q).card + ∑ z ∈ groups, cost z ≤ 2*k+1 at short
  rw [← Finset.sum_erase_add _ cost hg] at short
  have exact_cost : cost g = 2*k+1 := by omega
  have padding : (P ∆ Q).card = 0 := by omega
  refine ⟨g,hg,size,by omega,exact_cost,by simpa using padding,?_⟩
  intro z hz different
  have le := Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨different,hz⟩)
  have free : cost z = 0 := by omega
  simpa [cost] using free

end GMP.NearCapacity

