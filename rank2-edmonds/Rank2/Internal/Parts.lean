import Rank2.Internal.Atomic

/-! A hereditary predicate satisfying the two-marker rule can be
tested on the atomic parts of a central block. Empty interiors only
need the two-marker base case. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {V A : Type} [Monoid A] {G : Web V A}
    {C S T U W Y Z R : Set V} {i j u v : V}
    {D : Set V → Prop}

structure Composes (G : Web V A) (D : Set V → Prop) : Prop where
  mono : ∀ {S T}, S ⊆ T → D T → D S
  tiny : ∀ {i j}, G.edge i j → D (rim i j ∅)
  join : ∀ {S T : Set V} {i j}, Disjoint S T →
    i ∈ S → j ∈ T → G.edge i j → G.Between S T →
    D (insert j S) → D (insert i T) → D (S ∪ T)

namespace Group

theorem left (h : Group G i j S C) (hd : Disjoint S T) (he : Seal G i j S T) :
    Group G i j (S ∪ T) C := by
  refine ⟨h.sub.trans Set.subset_union_left,h.ne,h.fixed,?_⟩
  intro U hu hc hh
  rcases hh.side hu he with hs|ht
  · exact h.maximal _ hs hc hh
  · obtain ⟨x,hx⟩ := h.ne
    exact (Set.disjoint_left.mp hd (h.sub hx) (ht (hc hx))).elim

theorem right (h : Group G i j T C) (hd : Disjoint S T) (he : Seal G i j S T) :
    Group G i j (S ∪ T) C := by
  refine ⟨h.sub.trans Set.subset_union_right,h.ne,h.fixed,?_⟩
  intro U hu hc hh
  rcases hh.side hu he with hs|ht
  · obtain ⟨x,hx⟩ := h.ne
    exact (Set.disjoint_left.mp hd (hs (hc hx)) (h.sub hx)).elim
  · exact h.maximal _ ht hc hh

end Group

namespace Central

theorem join (h : Central G i j (S ∪ T)) (hc : Composes G D)
    (hd : Disjoint S T) (he : Seal G i j S T)
    (hs : D (rim i j S)) (ht : D (rim i j T)) : D (rim i j (S ∪ T)) := by
  have hd' : Disjoint (insert i S) (insert j T) := by
    rw [Set.disjoint_left]
    rintro x (rfl|hx) (rfl|hy)
    · exact G.irref _ h.pivot
    · exact h.lo (.inr hy)
    · exact h.hi (.inl hx)
    · exact Set.disjoint_left.mp hd hx hy
  rw [rim_swap] at ht
  have hh := hc.join hd' (.inl rfl) (.inl rfl) h.pivot (h.across he) hs ht
  rw [Set.insert_union,Set.union_insert,Set.insert_comm] at hh
  exact hh

theorem parts [Finite V] {R : Set V} (h : Central G i j R) (hc : Composes G D)
    (ha : ∀ C, Group G i j R C → Central G i j C → Atomic G (rim i j C) → D (rim i j C)) :
    D (rim i j R) := by
  by_cases hn : R = ∅
  · subst R; exact hc.tiny h.pivot
  by_cases hh : Strong G i j R
  · exact ha _ ⟨Set.Subset.rfl,Set.nonempty_iff_ne_empty.mpr hn,hh,
      fun _ hu _ _ => hu⟩ h (h.atomic hh)
  unfold Strong at hh
  push Not at hh
  obtain ⟨S,hs,he,h₁,h₂⟩ := hh
  have ht := Set.union_sdiff_cancel hs
  have hd : Disjoint S (R \ S) := Set.disjoint_left.mpr (fun _ hu hv => hv.2 hu)
  have h' : Central G i j (S ∪ (R \ S)) := by rw [ht]; exact h
  have hlt : S.ncard < R.ncard :=
    Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hs,h₂⟩)
  have hrt : (R \ S).ncard < R.ncard := by
    obtain ⟨x,hx⟩ := h₁
    exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset Set.sdiff_subset).mpr
      ⟨x,hs hx,fun hh => hh.2 hx⟩)
  have l := (h'.left he).parts hc (fun C hg => ha C (by
    have hl := hg.left hd he; rw [ht] at hl; exact hl))
  have r := (h'.right he).parts hc (fun C hg => ha C (by
    have hr := hg.right hd he; rw [ht] at hr; exact hr))
  have res := h'.join hc hd he l r
  rw [ht] at res
  exact res
termination_by R.ncard

end Central
end Rank2.Internal.Cut

