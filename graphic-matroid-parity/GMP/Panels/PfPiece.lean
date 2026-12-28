import GMP.Panels.PfProjection

/-!
# Propagating the crossing invariant through several projections
-/

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset

variable {V : Type} [DecidableEq V] {t : State V Bit} {U W X Y : Finset V} {x y z : V}
  {base : V → Bool} {M N : Finset (V × V)} {e : V × V}

structure Piece (t : State V Bit) (U W : Finset V) : Prop where
  sub : W ⊆ U
  rest : HasCover t.A (U \ W)

namespace Piece

theorem refl : Piece t U U := ⟨Subset.rfl,by rw [sdiff_self]; exact ⟨_,empty⟩⟩

theorem trans (h : Piece t U W) (g : Piece t W X) : Piece t U X := by
  obtain ⟨A,a⟩ := h.rest
  obtain ⟨B,b⟩ := g.rest
  have d : Disjoint (U \ W) (W \ X) :=
    disjoint_left.mpr (fun _ l r => (mem_sdiff.mp l).2 (mem_sdiff.mp r).1)
  have eq : U \ W ∪ W \ X = U \ X := by
    ext z
    have f := @h.sub z
    have k := @g.sub z
    simp only [mem_sdiff,mem_union]
    tauto
  have merged := join (t := t) d a b
  rw [eq] at merged
  exact ⟨g.sub.trans h.sub,_,merged⟩

theorem lift (h : Piece t U W) (g : OnSupport t W M) :
    ∃ N, OnSupport t U N ∧ M ⊆ N ∧ ∀ z ∈ N \ M, z.1 ∉ W ∧ z.2 ∉ W := by
  obtain ⟨P,p⟩ := h.rest
  have merged := join disjoint_sdiff_self_right g p
  rw [union_sdiff_of_subset h.sub] at merged
  refine ⟨_,merged,subset_union_left,?_⟩
  intro e m
  obtain ⟨a,n⟩ := mem_sdiff.mp m
  have b := (p.2 e ((mem_union.mp a).resolve_left n)).2
  exact ⟨(mem_sdiff.mp b.1).2,(mem_sdiff.mp b.2).2⟩

theorem crossing (h : Piece t U W) (g : OnSupport t W M) (incl : X ⊆ W)
    (one : ∀ N, OnSupport t U N → boundary X N = 1) : boundary X M = 1 := by
  obtain ⟨N,n,sub,off⟩ := h.lift g
  have eq : M.filter (Cross X) = N.filter (Cross X) := by
    apply Subset.antisymm (filter_subset_filter _ sub)
    intro e me
    obtain ⟨m,c⟩ := mem_filter.mp me
    refine mem_filter.mpr ⟨?_,c⟩
    by_contra no
    obtain ⟨l,r⟩ := off _ (mem_sdiff.mpr ⟨m,no⟩)
    exact c (iff_of_false (fun m => l (incl m)) (fun m => r (incl m)))
  rw [boundary,eq]
  exact one _ n

theorem once (h : Piece t U (X ∪ Y)) (d : Disjoint X Y)
    (one : ∀ N, OnSupport t U N → boundary X N = 1) : Once t X Y :=
  ⟨d,fun _ g => h.crossing g subset_union_left one⟩

theorem select [Fintype V] (d : Disjoint X Y) (nz : co t X x ≠ 0) :
    Piece t (X ∪ Y) (insert x Y) := by
  obtain ⟨m,h⟩ := exposed nz
  have eq : (X ∪ Y) \ insert x Y = X.erase x := by
    ext z
    simp only [mem_sdiff,mem_union,mem_insert,mem_erase]
    have imp : z ∈ X → z ∉ Y := fun p => disjoint_left.mp d p
    tauto
  exact ⟨insert_subset (mem_union_left _ m) subset_union_right,eq.symm ▸ h⟩

end Piece
end GMP.Panels.Pf
