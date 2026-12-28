import GMP.Panels.FrozenFold

/-!
# Every occupied child is bounded by the exposure of its parent
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open FoldPrice

def used (Q : UMP.Selection m) (i : ℕ) := h.base i < h.target i Q

instance (Q : UMP.Selection m) (i : ℕ) : Decidable (h.used Q i) := by
  unfold used
  infer_instance

theorem lowers (Q : UMP.Selection m) (i : ℕ) : h.base i ≤ h.target i Q :=
  Nat.le_add_right _ _

theorem target_mem (p : h.paid i Q M x) (hj : h.family.keep k j)
    (sub : h.members j ⊆ h.members i) :
    ∃ y ∈ h.members j, h.level y = h.target j Q := by
  by_cases mx : x ∈ h.members j
  · have bill := p.internal (h.pos hj) sub mx (h.split hj.1).1 (h.split_cross hj.1)
    rw [h.price_level,h.tip_height hj] at bill
    exact ⟨x,mx,by exact_mod_cast bill⟩
  have c := p.crossings _ (h.pos hj) sub
  rw [UMP.Frozen.hit,ite_eq_right mx,add_zero] at c
  obtain ⟨e,eq⟩ := Pf.crossing c
  obtain ⟨m,a⟩ := mem_filter.mp (show e ∈ M.filter (Cross (h.members j)) by simp [eq])
  have bill := (p.external (h.pos hj) sub m a (h.split hj.1).1 (h.split_cross hj.1)).2
  rw [h.price_level,h.tip_height hj] at bill
  exact ⟨_,exposed_mem a,by exact_mod_cast bill⟩

theorem ceiling (hi : h.family.keep k i) (p : h.paid i Q M x) (m : j ∈ h.children i) :
    h.base j + h.target j Q < h.day i := by
  obtain ⟨hj,sub,_⟩ := h.mem_children.mp m
  obtain ⟨z,mz,eq⟩ := h.target_mem p hj sub.1
  have le : h.level z + h.base j ≤ h.day j := (h.range hj.1 mz).2.2
  have lt := h.earlier hi m
  omega

theorem pulse_nonneg (hi : h.family.keep k i)
    (m : e ∈ h.exposedEdges i (h.support ∅ Q).real) : 0 ≤ h.pulse i u e := by
  obtain ⟨a,b⟩ := mem_filter.mp m
  rw [h.pulse_real hi b ((h.admissible (empty_subset _) Q).real_levels e a)]
  split_ifs <;> omega

theorem gain_nonneg (i f : ℕ) (Q : UMP.Selection m) (j : ℕ) :
    0 ≤ h.gainAt i f Q j := FoldPrice.nonneg (h.lowers Q j)

theorem child_gain (hi : h.family.keep k i) (p : h.paid i Q M x)
    (m : j ∈ h.children i) (f : ℕ) : h.gainAt i f Q j ≤ h.gainAt i f Q i := by
  rw [h.fold hi p f]
  exact le_add_of_nonneg_of_le (sum_nonneg (fun _ m => h.pulse_nonneg hi m))
    (single_le_sum (fun j _ => h.gain_nonneg i f Q j) m)

theorem target_le (hi : h.family.keep k i) (p : h.paid i Q M x)
    (m : j ∈ h.children i) (active : h.used Q j) :
    h.target j Q ≤ h.target i Q := by
  by_contra! hlt
  exact (h.child_gain hi p m (h.target j Q)).not_gt
    (FoldPrice.strict active (h.ceiling hi p m) hlt)

end GMP.Panels.FrozenChart
