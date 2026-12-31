import Rank2.Internal.Pending

/-! Projection and lifting of a boundary.  For each added row it
suffices to have an existing row and some pivot at which that row
represents the new row on the opposite set. Different rows can use
different pivots. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {V A : Type} [Monoid A] {G : Web V A}
    {C S T U W Y Z : Set V} {i j u v : V}

def Projects (G : Web V A) (Y S T : Set V) :=
  ∀ u ∈ Y, ∃ x ∈ S, ∃ z, G.edge x z ∧ ∀ w ∈ T, G.Fits x z u w

def Touch (G : Web V A) (S T : Set V) :=
  ∃ x ∈ S, ∃ z ∈ T, G.edge x z

def Linked (G : Web V A) (C : Set V) :=
  ∀ S ⊆ C, S.Nonempty → (C \ S).Nonempty → Touch G S (C \ S)

namespace Projects

theorem mono (h : Projects G Y S T) (hy : U ⊆ Y) (hs : S ⊆ W) (ht : Z ⊆ T) :
    Projects G U W Z := by
  intro u hu
  obtain ⟨x,hx,z,he,hf⟩ := h u (hy hu)
  exact ⟨x,hs hx,z,he,fun w hw => hf _ (ht hw)⟩

theorem union (h : Projects G Y S T) (hh : Projects G U S T) :
    Projects G (Y ∪ U) S T :=
  fun _ hu => hu.elim (h _) (hh _)

theorem small (h : Projects G Y S T) (hu : u ∈ Y) (hv : v ∈ T) (he : G.edge u v) :
    ∃ x ∈ S, G.edge x v := by
  obtain ⟨x,hx,z,hz,hf⟩ := h u hu
  exact ⟨x,hx,(((hf _ hv).edges hz).mp he).2⟩

theorem rows (h : Projects G Y S T) (ht : j ∈ T) (ha : G.Across i j S T) :
    G.Across i j Y T := by
  intro u hu w hw
  obtain ⟨x,hx,z,_,hf⟩ := h u hu
  exact (hf _ hw).prop (hf _ ht) (ha _ hx _ hw)

theorem lift (h : Projects G Y S W) (k : Projects G W T Y)
    (hs : S ⊆ Y) (ht : T ⊆ W) (he : Touch G S T) (hb : G.Between S T) :
    G.Between Y W := by
  obtain ⟨x,hx,z,hz,he⟩ := he
  have h₁ := (h.mono Set.Subset.rfl Set.Subset.rfl ht).rows hz (hb _ hx _ hz he)
  have h₂ := k.rows (hs hx) (h₁.transpose he)
  exact (h₂.transpose (G.symm he)).between he

end Projects

namespace Touch

theorem mono (h : Touch G S T) (hs : S ⊆ Y) (ht : T ⊆ W) : Touch G Y W := by
  obtain ⟨i,hi,j,hj,he⟩ := h
  exact ⟨i,hs hi,j,ht hj,he⟩

theorem symm (h : Touch G S T) : Touch G T S := by
  obtain ⟨i,hi,j,hj,he⟩ := h
  exact ⟨j,hj,i,hi,G.symm he⟩

theorem project (h : Touch G Y W) (hp : Projects G Y S W)
    (hq : Projects G W T Y) (hs : S ⊆ Y) : Touch G S T := by
  obtain ⟨i,hi,j,hj,he⟩ := h
  obtain ⟨x,hx,he'⟩ := hp.small hi hj he
  obtain ⟨z,hz,he''⟩ := hq.small hj (hs hx) (G.symm he')
  exact ⟨x,hx,z,hz,G.symm he''⟩

end Touch

namespace Linked

theorem touch (h : Linked G C) (hs : S ⊆ C) (ht : T ⊆ C)
    (hd : Disjoint S T) (hu : C ⊆ S ∪ T) (hS : S.Nonempty) (hT : T.Nonempty) :
    Touch G S T := by
  have he : C \ S = T := by
    apply Set.Subset.antisymm
    · exact fun u h => (hu h.1).resolve_left h.2
    · exact fun u h => ⟨ht h,fun hn => Set.disjoint_left.mp hd hn h⟩
  rw [← he] at hT ⊢
  exact h _ hs hS hT

end Linked

end Rank2.Internal.Cut

