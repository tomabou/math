import GMP.Panels.FrozenBudget

/-!
# Which original names can contribute directly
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

def exposedHere (i : ℕ) (z : Node n m) :=
  z ∈ h.members i ∧ ∀ j ∈ h.children i, z ∉ h.members j

theorem endpoint (hj : j < h.family.size) (p : Fin m) (b : Bool) :
    p ∈ h.pairs j ↔ Sum.inl (p,b) ∈ h.members j := by
  simp only [pairs,mem_filter,mem_univ,true_and]
  cases b
  · rfl
  · exact h.whole hj p

theorem real_token (hi : h.family.keep k i) {p : Fin m} {b : Bool}
    (direct : h.exposedHere i (.inl (p,b)))
    (nz : h.projected i Q (.inl (p,b)) ≠ 0) :
    Sum.inl (p,b) ∈ h.tokens i Q := by
  obtain ⟨level,m,_⟩ := h.projection nz
  have line := (h.endpoint hi.1 p b).mpr direct.1
  have present := h.surface_real.mp (mem_inter.mp m).2
  have edge : h.pairName p ∈ h.exposedEdges i (h.support ∅ Q).real := by
    refine mem_filter.mpr ⟨mem_image_of_mem _ present,(h.endpoint hi.1 p false).mp line,
      (h.endpoint hi.1 p true).mp line,?_⟩
    intro j mj mjl _
    have hj := (h.mem_children.mp mj).1.1
    exact direct.2 _ mj ((h.endpoint hj p b).mp ((h.endpoint hj p false).mpr mjl))
  refine mem_union_left _ (mem_biUnion.mpr ⟨_,edge,?_⟩)
  cases b <;> simp [ends,pairName,level]

theorem bud_token (hi : h.family.keep k i) (m : j ∈ h.children i)
    (nz : h.projected i Q (h.bud j) ≠ 0) : h.bud j ∈ h.tokens i Q := by
  obtain ⟨hj,sub,_⟩ := h.mem_children.mp m
  have a : h.used Q j := of_not_not (fun no => nz (h.dormant hi hj sub.1 no))
  refine mem_union_right _ (mem_biUnion.mpr ⟨_,m,?_⟩)
  simp [buds,a,(h.projection nz).1]

end GMP.Panels.FrozenChart
