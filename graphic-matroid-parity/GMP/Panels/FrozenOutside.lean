import GMP.Panels.FrozenTokens

/-!
# A bud outside a shell is above its internal ceiling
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

theorem late (hi : h.family.keep k i) (mx : x ∈ h.members i) (my : y ∉ h.members i) :
    (h.day i : ℤ) < h.prices.deadline x y := by
  rw [← h.node hi.1,Chart.nodeTime,Chart.deadline]
  have lt : (∑ K ∈ h.prices.cuts, h.prices.weight K * UMP.Frozen.inside K (x,y)) <
      ∑ K ∈ h.prices.cuts, if h.members i ⊆ K then h.prices.weight K else 0 := by
    apply sum_lt_sum
    · intro K m
      have w : 0 < h.prices.weight K := (mem_filter.mp m).2
      by_cases both : x ∈ K ∧ y ∈ K
      · have le := (h.laminar _ (h.pos hi) _ m x mx both.1).resolve_right
          (fun r => my (r both.2))
        simp [UMP.Frozen.inside,both,le]
      · simp only [UMP.Frozen.inside,ite_eq_right both,mul_zero]
        split <;> omega
    · have w : 0 < h.prices.weight (h.members i) := (mem_filter.mp (h.pos hi)).2
      exact ⟨_,h.pos hi,by simp [UMP.Frozen.inside,my,w]⟩
  omega

theorem bud_above (hi : h.family.keep k i) (hj : h.family.keep k j)
    (sub : h.members j ⊆ h.members i) (out : h.bud j ∉ h.members i) :
    h.day i < h.base i + h.level (h.bud j) := by
  obtain ⟨p,m,_⟩ := h.split hj.1
  have eq : (h.tip j,h.bud j) = (h.tip i,h.bud i) := by
    by_contra no
    exact out ((h.paired hi.1 p no).mp (sub m))
  have le := h.late hi (sub m) out
  have z := (h.admissible (empty_subset _) ∅).dummy_levels _ p
  rw [Chart.slack,h.price_level,h.price_level] at z
  change h.day i < h.level (h.tip i) + _
  have same := (Prod.mk.inj eq).1
  rw [same] at z le
  dsimp only at z
  omega

theorem assigned (hi : h.family.keep k i) (p : h.paid i Q M x)
    (m : j ∈ h.children i) (eq : h.target i Q = h.level (h.bud j)) :
    h.bud j ∈ h.members i := by
  by_contra out
  obtain ⟨hj,sub,_⟩ := h.mem_children.mp m
  have above := h.bud_above hi hj sub.1 out
  obtain ⟨z,mz,level⟩ := h.target_mem p hi Subset.rfl
  have inside : h.level z + h.base i ≤ h.day i := (h.range hi.1 mz).2.2
  omega

end GMP.Panels.FrozenChart
