import GMP.Panels.FrozenChild

/-!
# Children in the tree obtained by contracting zero price gaps
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}

def day (i : ℕ) := 2 * (h.family.row i).round + 1

noncomputable def children (i : ℕ) := by
  classical
  exact (Finset.range h.family.size).filter
    (fun j => h.family.keep k j ∧ h.prices.Parent (h.members j) (h.members i))

theorem mem_children :
    j ∈ h.children i ↔ h.family.keep k j ∧ h.prices.Parent (h.members j) (h.members i) := by
  classical
  rw [children,mem_filter,mem_range]
  exact and_iff_right_of_imp fun a => a.1.1

theorem before (hi : h.family.keep k i) (m : j ∈ h.children i) : j < i := by
  obtain ⟨hj,s,_⟩ := h.mem_children.mp m
  exact h.frame.date.order j hj.1 i hi.1 (fun e => s.2 (by rw [e])) s.1

theorem child_disjoint (mj : j ∈ h.children i) (mu : u ∈ h.children i) (ne : j ≠ u) :
    Disjoint (h.members j) (h.members u) := by
  obtain ⟨hj,p⟩ := h.mem_children.mp mj
  obtain ⟨hu,q⟩ := h.mem_children.mp mu
  apply disjoint_left.mpr
  intro z a b
  have distinct : h.members j ≠ h.members u := fun e =>
    ne (h.frame.date.distinct hj.1 hu.1 e)
  rcases h.laminar _ (h.pos hj) _ (h.pos hu) z a b with l|r
  · exact q.1.2 (p.2 _ (h.pos hu) ⟨l,fun rev => distinct (Subset.antisymm l rev)⟩)
  · exact p.1.2 (q.2 _ (h.pos hj) ⟨r,fun rev => distinct (Subset.antisymm rev r)⟩)

theorem child_of (hi : h.family.keep k i) (hj : h.family.keep k j) (sub : h.members j ⊂ h.members i) :
    ∃ u ∈ h.children i, h.members j ⊆ h.members u := by
  let W := (Finset.range h.family.size).filter
    (fun u => h.family.keep k u ∧ h.members j ⊆ h.members u ∧ h.members u ⊂ h.members i)
  have non : W.Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr hj.1,hj,Subset.rfl,sub⟩⟩
  obtain ⟨u,mem,max⟩ := exists_max_image W (fun u => (h.members u).card) non
  obtain ⟨_,hu,above,proper⟩ := mem_filter.mp mem
  refine ⟨u,h.mem_children.mpr ⟨hu,proper,?_⟩,above⟩
  intro K mk below
  obtain ⟨p,hp,e⟩ := (h.frame.date.range_pos _).mp mk
  change h.members p = K at e
  subst K
  obtain ⟨v,_⟩ := (h.split hu.1).2
  rcases h.clock.laminar _ (h.frame.date.member hp.1) _
    (h.frame.date.member hi.1) _ (below.1 v) (proper.1 v) with l|r
  · by_contra no
    have k : p ∈ W := mem_filter.mpr
      ⟨mem_range.mpr hp.1,hp,above.trans below.1,l,no⟩
    exact (card_lt_card below).not_ge (max p k)
  · exact r

end GMP.Panels.FrozenChart
