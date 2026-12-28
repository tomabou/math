import GMP.Panels.FrozenWitness

/-!
# Target levels along arbitrary chains
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}

theorem used_iff : h.used Q i ↔ (Q ∩ h.pairs i).Nonempty := by
  rw [used,target,lt_add_iff_pos_right,card_pos]

theorem pair_subset (sub : h.members j ⊆ h.members i) : h.pairs j ⊆ h.pairs i := by
  intro p m
  exact mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp m).2⟩

theorem used_ancestor (sub : h.members j ⊆ h.members i) (a : h.used Q j) : h.used Q i := by
  rw [h.used_iff] at a ⊢
  exact a.mono (inter_subset_inter_left (h.pair_subset sub))

theorem base_le (hi : h.family.keep k i) (hj : h.family.keep k j)
    (sub : h.members j ⊆ h.members i) : h.base i ≤ h.base j :=
  (h.range hi.1 (sub (h.split hj.1).2.1)).2.1

namespace Witness

variable {h} (w : h.Witness i Q)
include w

theorem target_mono (hj : h.family.keep k j) (sub : h.members j ⊆ h.members i)
    (a : h.used Q j) : h.target j Q ≤ h.target i Q := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases rev : h.members i ⊆ h.members j
    · have eq := h.frame.date.distinct w.keep.1 hj.1 (Subset.antisymm rev sub)
      rw [eq]
    obtain ⟨u,m,s⟩ := h.child_of w.keep hj ⟨sub,rev⟩
    obtain ⟨hu,up,_⟩ := h.mem_children.mp m
    obtain ⟨_,_,_,p⟩ := w.paid
    exact (ih u (h.before w.keep m) (w.descend hu up.1) s).trans
      (h.target_le w.keep p m (h.used_ancestor s a))

end Witness
end GMP.Panels.FrozenChart
