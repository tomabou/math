import FastLDMI.Arms.Shadow

/-! # A one-pair component -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f g : V → K} {p q : V}

omit [Fintype V] in
theorem Binary.only_pair (b : Binary h) (m : Whole h s)
    (a : p ∈ s) (n : s.card ≤ 2) : ∃ q, q ≠ p ∧ s = {p,q} := by
  obtain ⟨q,k,d⟩ := b.mate p
  refine ⟨q,d,(eq_of_subset_of_card_le ?_ ?_).symm⟩
  · exact insert_subset a (singleton_subset_iff.mpr (m p a q k))
  simp [Ne.symm d,n]

def singletonSite (K : Type) [Field K] (s : Finset V) (p : V) : Site V K :=
  ⟨s,p,Star.unitVec K p⟩

theorem Clean.single (k : Clean h B s) (m : p ∈ s) (n : s.card ≤ 2) :
    (singletonSite K s p).Active h B := by
  refine ⟨k.whole,m,by simp [singletonSite],?_⟩
  obtain ⟨q,d,rfl⟩ := k.binary.only_pair k.whole m n
  intro r b
  have nq : r q ≠ 0 := by
    intro y; apply b
    intro j u
    change j ∈ ({p,q} : Finset V) at u
    simp only [mem_insert,mem_singleton] at u
    rcases u with rfl|rfl <;> simp [singletonSite,y,d]
  have t := k.broken Subset.rfl k.whole ⟨p,m⟩
  refine ⟨_,Subset.rfl,k.whole,t.test.mpr ?_⟩
  intro z e g l
  have v : z p = 0 := by simpa [singletonSite] using g
  have w : z q = 0 := by
    rw [dotProduct,sum_eq_single_of_mem q (mem_univ _)] at l
    · exact (mul_eq_zero.mp l).resolve_left nq
    intro x _ y
    by_cases u : x = p
    · rw [u,v,mul_zero]
    rw [e.1 _ (by simp [u,y]),mul_zero]
  ext x
  by_cases u : x = p
  · rw [u];exact v
  by_cases y : x = q
  · rw [y];exact w
  exact e.1 _ (by simp [u,y])

omit [Fintype V] [DecidableEq V] in
theorem Cross.both (c : Cross B s t f g) (a : t.Nonempty) :
    ∃ u v, Cross B s t u v ∧ ∃ j ∈ t, v j ≠ 0 := by
  by_cases n : ∃ j ∈ t, g j ≠ 0
  · obtain ⟨j,m,a⟩ := n
    exact ⟨f,g,c,_,m,a⟩
  push Not at n
  obtain ⟨i,m⟩ := a
  refine ⟨0,1,⟨c.disjoint,fun j y l z => ?_⟩,i,m,one_ne_zero⟩
  simp [c.entries _ y _ z,n _ z]

end FastLDMI.Arms
