import GMP.Panels.Pf

/-!
# Binary determinant as an unoriented matching sum
-/

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset

variable {V : Type} [DecidableEq V] {t : State V Bit} {U W X Y : Finset V} {x y z : V}
  {base : V → Bool} {M N : Finset (V × V)} {e : V × V}
  {I : Type} [Fintype I] [DecidableEq I] {L : Selection V I}

omit [DecidableEq I] in
theorem distinct (L : Selection V I) : Function.Injective L.edges := by
  intro σ τ eq
  ext i
  have mem : L.edge σ i ∈ L.edges τ := eq ▸ mem_image_of_mem _ (mem_univ _)
  obtain ⟨j,_,e⟩ := mem_image.mp mem
  have ji : j = i := L.col_injective (congrArg Prod.snd e)
  subst j
  exact L.row_injective (congrArg Prod.fst e.symm)

theorem edges {σ : Equiv.Perm I} (nz : L.term t.A σ ≠ 0) :
    OnSupport t L.vertices (L.edges σ) := by
  refine ⟨L.matches_vertices _,?_⟩
  intro e m
  refine ⟨L.term_nonzero nz m,?_⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  exact ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ (σ i))),
    mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩

variable [Fintype V]

theorem det (bi : Bipartite base t.A) (cols : ∀ i, base (L.col i) = false) :
    (L.minor t.A).det = value t L.vertices := by
  rw [L.det_sum,Pf.sum]
  let T := Finset.univ.filter (fun σ => L.term t.A σ ≠ 0)
  have sub : (∑ σ, L.term t.A σ) = ∑ σ ∈ T, L.term t.A σ :=
    (sum_subset (filter_subset _ _) fun σ m no =>
      not_not.mp fun nz => no (mem_filter.mpr ⟨m,nz⟩)).symm
  rw [sub]
  apply sum_bij (fun σ _ => L.edges σ)
  · exact fun σ m => mem_terms.mpr (edges (mem_filter.mp m).2)
  · exact fun _ _ _ _ e => distinct L e
  · intro M m
    obtain ⟨h,n⟩ := mem_terms.mp m
    obtain ⟨σ,e,f⟩ := Selection.term_of_matching h cols bi (fun q m => (n q m).1)
    exact ⟨σ,mem_filter.mpr ⟨mem_univ _,f⟩,e⟩
  · exact fun σ m => nonzero _ (mem_filter.mp m).2

end GMP.Panels.Pf
