import Rank2.Internal.Narrow

/-! Contract the two fixed markers only at the end. The remaining
rank tests can be directed, so their strongly connected parts suffice.
The closed-set formulation avoids any reliance on a particular
choice of topological order. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {V A : Type} [Monoid A] {G : Web V A}
    {C S T U W Y Z R : Set V} {i j u v : V}

def Atomic (G : Web V A) (C : Set V) :=
  ∀ S ⊆ C, G.Between S (C \ S) → S.Subsingleton ∨ (C \ S).Subsingleton

def Strong (G : Web V A) (i j : V) (C : Set V) :=
  ∀ S ⊆ C, Seal G i j S (C \ S) → S = ∅ ∨ S = C

structure Group (G : Web V A) (i j : V) (R C : Set V) : Prop where
  sub : C ⊆ R
  ne : C.Nonempty
  fixed : Strong G i j C
  maximal : ∀ T ⊆ R, C ⊆ T → Strong G i j T → T ⊆ C

theorem Strong.side (h : Strong G i j C) (hc : C ⊆ S ∪ T)
    (hs : Seal G i j S T) : C ⊆ S ∨ C ⊆ T := by
  have he := h (C ∩ S) Set.inter_subset_left (by
    intro x hx y hy
    exact hs _ hx.2 _ ((hc hy.1).resolve_left fun h => hy.2 ⟨hy.1,h⟩))
  rcases he with he|he
  · right
    intro x hx
    exact (hc hx).resolve_left (fun hh => by
      have he' : x ∈ C ∩ S := ⟨hx,hh⟩
      rw [he] at he'
      exact he')
  · left
    nth_rw 1 [← he]
    exact Set.inter_subset_right

namespace Central

theorem restrict_pair (h : Central G i j R) (hs : S ⊆ rim i j R)
    (hb : G.Between S (rim i j R \ S)) (hi : i ∈ S) (hj : j ∉ S)
    (hc : Strong G i j R) :
    S.Subsingleton ∨ (rim i j R \ S).Subsingleton := by
  have he := hc (R ∩ S) Set.inter_subset_left (by
    intro x hx y hy
    exact hb _ hi _ ⟨.inl rfl,hj⟩ h.pivot _ hx.2 _
      ⟨.inr (.inr hy.1),fun h => hy.2 ⟨hy.1,h⟩⟩)
  rcases he with he|he
  · left
    suffices S ⊆ {i} from Set.subsingleton_singleton.anti this
    intro x hx
    rcases hs hx with rfl|rfl|hr
    · contradiction
    · rfl
    · have he' : x ∈ R ∩ S := ⟨hr,hx⟩
      rw [he] at he'
      exact False.elim he'
  · right
    suffices rim i j R \ S ⊆ {j} from Set.subsingleton_singleton.anti this
    intro x hx
    rcases hx.1 with rfl|rfl|hr
    · rfl
    · exact (hx.2 hi).elim
    · have he' : x ∈ R ∩ S := he.symm ▸ hr
      exact (hx.2 he'.2).elim

theorem atomic (h : Central G i j R) (hc : Strong G i j R) :
    Atomic G (rim i j R) := by
  intro S hs hb
  have hs' : rim i j R \ (rim i j R \ S) = S := by
    ext x
    have hx := @hs x
    simp only [Set.mem_sdiff]
    tauto
  have hb' : G.Between (rim i j R \ S) (rim i j R \ (rim i j R \ S)) := by
    rw [hs']; exact hb.transpose
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · right
      apply h.rigid _ _ hb'
      rintro x ⟨(rfl|rfl|hr),hn⟩
      · contradiction
      · contradiction
      · exact hr
    · exact h.restrict_pair hs hb hi hj hc
  by_cases hj : j ∈ S
  · have he := h.restrict_pair Set.sdiff_subset hb' ⟨.inr (.inl rfl),hi⟩
      (fun hh => hh.2 hj) hc
    rw [hs'] at he
    exact he.symm
  left
  apply h.rigid _ _ hb
  intro x hx
  rcases hs hx with rfl|rfl|hr
  · contradiction
  · contradiction
  · exact hr

theorem across (h : Central G i j (S ∪ T)) (he : Seal G i j S T) :
    G.Between (insert i S) (insert j T) := by
  refine Web.Across.between (i := i) (z := j) ?_ h.pivot
  rintro x (rfl|hx) y hy
  · exact Web.fits_row h.pivot y
  rcases hy with rfl|hy
  · exact Web.fits_col h.pivot x
  · exact he _ hx _ hy

end Central
end Rank2.Internal.Cut

