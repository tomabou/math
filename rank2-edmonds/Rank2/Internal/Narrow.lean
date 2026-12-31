import Rank2.Internal.Projection

/-! Contract one side of a cut to a single marker. Connectivity
survives and a further cut on the retained side lifts to the old
one. These statements also apply to width-one graph splits. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {V A : Type} [Monoid A] {G : Web V A}
    {C S T U W Y Z : Set V} {i j u v : V}

structure Narrow (G : Web V A) (Y C : Set V) (j : V) : Prop where
  sub : C ⊆ Y
  marker : j ∈ C
  represent : ∀ z ∈ Y \ C, ∃ t, G.edge j t ∧ ∀ w ∈ C, w ≠ j → G.Fits j t z w

namespace Narrow

theorem touches (h : Narrow G Y C j) (hl : Linked G Y) (hs : S ⊆ C)
    (hn : S.Nonempty) (hj : j ∉ S) : Touch G S (C \ S) := by
  obtain ⟨u,hu,v,hv,he⟩ := hl S (hs.trans h.sub) hn ⟨j,h.sub h.marker,hj⟩
  by_cases hv' : v ∈ C
  · exact ⟨u,hu,v,⟨hv',hv.2⟩,he⟩
  obtain ⟨t,ht,hh⟩ := h.represent v ⟨hv.1,hv'⟩
  have he' := (((hh u (hs hu) (fun e => by subst u; contradiction)).edges ht).mp (G.symm he)).2
  exact ⟨u,hu,j,⟨h.marker,hj⟩,G.symm he'⟩

theorem linked (h : Narrow G Y C j) (hl : Linked G Y) : Linked G C := by
  intro S hs h₁ h₂
  by_cases hj : j ∈ S
  · have hh := h.touches hl Set.sdiff_subset h₂ (fun h => h.2 hj)
    exact hh.symm.mono (fun i hi => by
      by_contra hx
      exact hi.2 ⟨hi.1,hx⟩) Set.Subset.rfl
  exact h.touches hl hs h₁ hj

theorem lift (h : Narrow G Y C j) (hl : Linked G Y) (hs : S ⊆ C)
    (hj : j ∉ S) (hb : G.Between S (C \ S)) : G.Between S (Y \ S) := by
  by_cases hn : S.Nonempty
  · obtain ⟨u,hu,v,hv,he⟩ := h.touches hl hs hn hj
    have hh := hb _ hu _ hv he
    refine Web.Across.between (i := u) (z := v) ?_ he
    intro x hx z hz
    by_cases hz' : z ∈ C
    · exact hh x hx z ⟨hz',hz.2⟩
    obtain ⟨t,ht,hf⟩ := h.represent z ⟨hz.1,hz'⟩
    have hv' := ((hh x hx j ⟨h.marker,hj⟩).transpose he)
    have hn' : ∀ w ∈ S, G.Fits j t z w :=
      fun w hw => hf w (hs hw) (fun e => by subst w; contradiction)
    exact ((hn' x hx).prop (hn' u hu) hv').transpose (G.symm he)
  exact fun i hi => False.elim (hn ⟨i,hi⟩)

end Narrow

def rim (i j : V) (R : Set V) := insert j (insert i R)

theorem rim_swap (i j : V) (R : Set V) : rim i j R = rim j i R := Set.insert_comm ..

theorem rim_mono (i j : V) (h : S ⊆ T) : rim i j S ⊆ rim i j T :=
  Set.insert_subset_insert (Set.insert_subset_insert h)

structure Central (G : Web V A) (i j : V) (R : Set V) : Prop where
  pivot : G.edge i j
  lo : i ∉ R
  hi : j ∉ R
  linked : Linked G (rim i j R)
  rigid : ∀ S ⊆ R, G.Between S (rim i j R \ S) → S.Subsingleton

def Seal (G : Web V A) (i j : V) (S T : Set V) :=
  ∀ u ∈ S, ∀ w ∈ T, G.Fits i j u w

namespace Central

theorem swap (h : Central G i j S) : Central G j i S := by
  refine ⟨G.symm h.pivot,h.hi,h.lo,?_,?_⟩ <;> rw [rim_swap]
  · exact h.linked
  · exact h.rigid

theorem narrow (h : Central G i j (S ∪ T)) (he : Seal G i j S T) :
    Narrow G (rim i j (S ∪ T)) (rim i j S) j := by
  refine ⟨rim_mono i j Set.subset_union_left,.inl rfl,?_⟩
  intro z hz
  have hzt : z ∈ T := by simp only [rim,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_union] at hz; tauto
  refine ⟨i,G.symm h.pivot,?_⟩
  rintro w (rfl|rfl|hw) hn
  · exact (hn rfl).elim
  · exact Web.fits_col (G.symm h.pivot) _
  · exact (he _ hw _ hzt).transpose h.pivot

theorem left (h : Central G i j (S ∪ T)) (he : Seal G i j S T) : Central G i j S := by
  have hn := h.narrow he
  refine ⟨h.pivot,fun h' => h.lo (.inl h'),fun h' => h.hi (.inl h'),hn.linked h.linked,?_⟩
  intro U hu hb
  have hs : U ⊆ S ∪ T := hu.trans Set.subset_union_left
  exact h.rigid U hs (hn.lift h.linked (fun _ hv => .inr (.inr (hu hv)))
    (fun hj => h.hi (hs hj)) hb)

theorem right (h : Central G i j (S ∪ T)) (he : Seal G i j S T) : Central G i j T := by
  have h' := h.swap
  rw [Set.union_comm] at h'
  exact (h'.left (fun x hx y hy => (he _ hy _ hx).transpose h.pivot)).swap

end Central
end Rank2.Internal.Cut

