import NR15.Tier.Counts

/-! A row owner can introduce only a bit carried by a column-side
incidence. The single such incidence is exceptional and costs zero. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Incidence.Merge
open Finset
variable {C E I : Type} [Fintype C] [Fintype E] [DecidableEq C] [DecidableEq E]
  [DecidableEq I] [Nonempty C] [Nonempty E] (m : Merge C E I)

def covered (c : C) := used m.col (m.labels c) (m.block c)
def cover := used m.col m.combined m.root

theorem covers (c : C) : m.covered c ⊆ m.cover := by
  intro i hi
  obtain ⟨t,x,hx,p,r⟩ := mem_used.mp hi
  exact mem_used.mpr ⟨mem_biUnion.mpr ⟨_,mem_univ _,t⟩,x,m.contains _ hx,p,r⟩

theorem witness (c : C) {i : I} (hi : i ∈ m.block c) (e : E) (a : Bool)
    (h : i ∈ m.edge e a) :
    ∃ f ∈ m.part c, i ∈ m.edge f (m.owner c f) := by
  obtain ⟨f,hf,t⟩ := m.geometry.witness m.cycle c e a
  have s : bits (m.edge e a) i = bits (m.edge f (m.owner c f)) i := t _ hi
  exact ⟨f,hf,by simpa [bits,h] using s⟩

theorem paid_row (one : m.geometry.totalCost = 1) (c : C) {i : I}
    (hi : i ∈ m.block c) (e : E) (h : i ∈ m.edge e false) :
    i ∈ m.covered c := by
  obtain ⟨f,hf,t,r⟩ := m.geometry.single_col m.cycle one c e
  have s : bits (m.edge e false) i = bits (m.edge f (m.owner c f)) i := r _ hi
  exact mem_used.mpr ⟨hi,_, m.inside _ _ hf, (m.side _ _).trans t,by simpa [bits,h] using s⟩

theorem fresh (c : C) {i : I} (hi : i ∈ m.block c) (live : i ∈ m.cover)
    (n : i ∉ m.covered c) :
    ∃ f ∈ m.part c, i ∈ m.edge f (m.owner c f) ∧ m.owner c f = true := by
  obtain ⟨_,x,hx,q,h⟩ := mem_used.mp live
  have hit : ∃ e ∈ m.part c, i ∈ m.edge e (m.owner c e) := by
    rcases m.mem_combined.mp hx with ⟨d,hd⟩ | ⟨e,a,rfl⟩
    · by_cases eq : c = d
      · subst d
        exact False.elim (n (mem_used.mpr ⟨hi,x,hd,q,h⟩))
      obtain ⟨e,he,_⟩ := m.geometry.get_anchor d false
      have miss := disjoint_left.mp (m.sep _ _ eq) hi
      exact m.witness _ hi _ _ ((m.agree _ _ hd _ (m.inside d e he) _ miss).mp h)
    · exact m.witness _ hi _ _ h
  obtain ⟨f,hf,h⟩ := hit
  refine ⟨f,hf,h,?_⟩
  by_contra! e
  have t : m.owner c f = false := by cases p : m.owner c f <;> simp_all
  exact n (mem_used.mpr ⟨hi,_,m.inside _ _ hf,(m.side _ _).trans t,h⟩)

theorem no_fresh (one : m.geometry.totalCost = 1) (c : C) {i : I} (hi : i ∈ m.block c)
    (live : i ∈ m.cover) : i ∈ m.covered c := by
  obtain ⟨_,x,hx,q,h⟩ := mem_used.mp live
  rcases m.mem_combined.mp hx with ⟨d,hd⟩ | ⟨e,a,rfl⟩
  · by_cases eq : c = d
    · subst d
      exact mem_used.mpr ⟨hi,x,hd,q,h⟩
    obtain ⟨e⟩ := ‹Nonempty E›
    obtain ⟨f,hf,t,_⟩ := m.geometry.single_col m.cycle one d e
    have miss := disjoint_left.mp (m.sep _ _ eq) hi
    have k := (m.agree _ _ hd _ (m.inside d f hf) _ miss).mp h
    have u : m.owner d f = false := t
    rw [u] at k
    exact m.paid_row one _ hi _ k
  · rw [m.side] at q
    subst a
    exact m.paid_row one _ hi _ h

variable (bound : ∀ c, Bound m.col (m.block c) (m.labels c))
include bound in
theorem local_pay (c : C) :
    (m.cover ∩ m.block c).card ≤ (m.covered c).card +
      if m.geometry.totalCost = 1 then 0 else m.geometry.colCost c := by
  split
  next one =>
    rw [add_zero]
    exact card_le_card (fun _ h => m.no_fresh one c (mem_inter.mp h).2 (mem_inter.mp h).1)
  let freshSet (e : E) := ((m.edge e (m.owner c e)) ∩ m.block c) \ m.covered c
  have sub : m.cover ∩ m.block c ⊆ m.covered c ∪ (m.part c).biUnion freshSet := by
    intro i h
    obtain ⟨hi,hc⟩ := mem_inter.mp h
    by_cases n : i ∈ m.covered c
    · exact mem_union_left _ n
    obtain ⟨e,he,t,_⟩ := m.fresh c hc hi n
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,he,mem_sdiff.mpr ⟨mem_inter.mpr ⟨t,hc⟩,n⟩⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro e he
  change (freshSet e).card ≤ (m.owner c e).toNat
  cases t : m.owner c e with
  | true => exact (bound c).single _ (m.inside c e he)
  | false =>
    have z : freshSet e = ∅ := by
      apply sdiff_eq_empty_iff_subset.mpr
      intro i hi
      obtain ⟨h,p⟩ := mem_inter.mp hi
      exact mem_used.mpr ⟨p,_,m.inside _ _ he,(m.side _ _).trans t,h⟩
    simp [z]

end NR15.Tier.Incidence.Merge
