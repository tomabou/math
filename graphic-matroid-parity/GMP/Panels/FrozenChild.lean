import GMP.Panels.FrozenLocal

/-!
# Restriction of a projected cofactor to a descendant

After deleting a coordinate in the descendant, no remaining edge
can leave it. Its cofactor sum factors, with a common outside scalar.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j : ℕ}

noncomputable def projected (i : ℕ) (Q : UMP.Selection m) (x : Node n m) :=
  if h.level x = h.target i Q then h.weight i Q x else 0

noncomputable def multiplier (i j : ℕ) (Q : UMP.Selection m) :=
  Pf.value t (h.zone i Q \ h.zone j Q)

theorem projection (nz : h.projected i Q x ≠ 0) :
    h.level x = h.target i Q ∧ x ∈ h.zone i Q ∧ h.weight i Q x ≠ 0 := by
  unfold projected at nz
  split at nz
  · exact ⟨by assumption,(Pf.exposed nz).1,nz⟩
  · contradiction

theorem zones (sub : h.members j ⊆ h.members i) : h.zone j Q ⊆ h.zone i Q :=
  inter_subset_inter_right sub

theorem inherited (hi : h.family.keep k i) (hj : h.family.keep k j)
    (sub : h.members j ⊆ h.members i) (mx : x ∈ h.members j)
    (nz : h.projected i Q x ≠ 0) : h.target j Q = h.target i Q := by
  obtain ⟨eq,_,on⟩ := h.projection nz
  obtain ⟨_,p⟩ := h.paid_of hi on eq
  have bill := p.internal (h.pos hj) sub mx (h.split hj.1).1 (h.split_cross hj.1)
  rw [h.tip_height hj,h.price_level,eq] at bill
  exact_mod_cast bill.symm

theorem factor (hi : h.family.keep k i) (hj : h.family.keep k j)
    (sub : h.members j ⊆ h.members i) (mx : x ∈ h.members j)
    (eq : h.level x = h.target i Q) :
    h.weight i Q x = h.weight j Q x * h.multiplier i j Q := by
  let X := h.zone j Q
  let Y := h.zone i Q \ X
  have incl : X ⊆ h.zone i Q := h.zones sub
  by_cases m : x ∈ h.zone i Q
  · have xX : x ∈ X := mem_inter.mpr ⟨mx,(mem_inter.mp m).2⟩
    have no : x ∉ Y := fun g => (mem_sdiff.mp g).2 xX
    have d : Disjoint X Y := disjoint_sdiff_self_right
    have split : (h.zone i Q).erase x = X.erase x ∪ Y := by
      have s : X ∪ Y = h.zone i Q := union_sdiff_of_subset incl
      rw [← s,erase_union_distrib,erase_eq_of_notMem no]
    rw [weight,weight,Pf.co,Pf.co,ite_eq_left m,ite_eq_left xX,split,multiplier]
    apply Pf.factor (d.mono_left (erase_subset _ _))
    intro M on e me
    rw [← split] at on
    have paid := h.paid_of_term hi m on eq
    have same : e.1 ∈ h.members j ↔ e.2 ∈ h.members j := by
      by_contra no
      have hit : e ∈ M.filter (Cross (h.members j)) := mem_filter.mpr ⟨me,no⟩
      rw [paid.closed (h.pos hj) sub mx] at hit
      exact notMem_empty _ hit
    have iff (z) (p : z ∈ (h.zone i Q).erase x) :
        z ∈ X.erase x ↔ z ∈ h.members j := by
      obtain ⟨ne,mem⟩ := mem_erase.mp p
      rw [mem_erase,and_iff_right ne]
      rw [show X = h.members j ∩ h.surface Q from rfl,mem_inter]
      exact and_iff_left (mem_inter.mp mem).2
    rw [iff _ (on.2 e me).2.1,iff _ (on.2 e me).2.2,same]
  · exact (Pf.zero m).trans (by rw [weight,Pf.zero (mt (@incl x) m),zero_mul])

theorem project_child (hi : h.family.keep k i) (hj : h.family.keep k j)
    (sub : h.members j ⊆ h.members i) (mx : x ∈ h.members j)
    (eq : h.target j Q = h.target i Q) :
    h.projected i Q x = h.projected j Q x * h.multiplier i j Q := by
  rw [projected,projected,eq]
  split
  · exact h.factor hi hj sub mx (by assumption)
  · simp

end GMP.Panels.FrozenChart
