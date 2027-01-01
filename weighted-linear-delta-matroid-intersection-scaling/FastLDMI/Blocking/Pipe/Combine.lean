import FastLDMI.Blocking.Pipe.Shape

/-! Two failed comparisons with a common nonzero endpoint may be
joined, including when the common endpoint has only internal input. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}


omit [Fintype I]

theorem Guide.base (h : Guide A S L) (m : i ∈ L \ S) :
    Dye A S L {i} (A i) := by
  refine ⟨singleton_subset_iff.mpr m,?_,fun _ z => ?_⟩
  · obtain ⟨j,t,p⟩ := h.field i m
    exact ⟨j,mem_sdiff.mpr ⟨t,fun y => p (h.upper i j (mem_singleton.mp y).symm.le)⟩,p⟩
  rw [mem_singleton.mp z]
  exact Along.refl ..

theorem Guide.earlier (h : Guide A S L) (a : U ⊆ L \ S)
    (v : U.Nonempty) :
    ∃ i ∈ U, Signal (L \ U) (A i) := by
  let i := U.min' v
  have m : i ∈ U := min'_mem U v
  obtain ⟨j,t,z⟩ := h.field _ (a m)
  exact ⟨i,m,j,mem_sdiff.mpr ⟨t,fun q => z (h.upper i j (min'_le _ _ q))⟩,z⟩

theorem Dye.rebase (h : Dye A S L U p) (a : Along (L \ U) p x)
    (e : Signal (L \ U) x) : Dye A S L U x :=
  ⟨h.sub,e,fun i m => (a.rev e).chain (h.one i m)⟩

theorem Dye.sub_left (m : i ∈ U) (h : Dye A S L U p) :
    Along (L \ (U ∪ V)) p (A i) :=
  (h.one i m).sub (sdiff_subset_sdiff Subset.rfl subset_union_left)

theorem Dye.sub_right (m : i ∈ V) (h : Dye A S L V p) :
    Along (L \ (U ∪ V)) p (A i) :=
  (h.one i m).sub (sdiff_subset_sdiff Subset.rfl subset_union_right)

theorem Dye.remainder (h : Guide A S L) (a : Dye A S L U p)
    (b : Dye A S L V r) :
    Signal (L \ (U ∪ V)) p ∨ Signal (L \ (U ∪ V)) r := by
  by_cases v : (U ∪ V).Nonempty
  · obtain ⟨i,m,z⟩ := h.earlier (union_subset a.sub b.sub) v
    rcases mem_union.mp m with u|u
    · exact Or.inl ((a.sub_left u).lit z)
    exact Or.inr ((b.sub_right u).lit z)
  rw [not_nonempty_iff_eq_empty.mp v,sdiff_empty]
  exact Or.inl (a.lit.mono sdiff_subset)

theorem Dye.common (h : Guide A S L) (a : Dye A S L U p)
    (b : Dye A S L V r) (e : Signal L x)
    (l : Along (L \ U) p x) (t : Along (L \ V) r x) :
    ∃ y, (Signal (L \ U) y ∨ Signal (L \ V) y) ∧
      Along (L \ U) p y ∧ Along (L \ V) r y := by
  by_cases n : (U ∩ V).Nonempty
  · obtain ⟨i,m,j,q,k⟩ := h.earlier (inter_subset_left.trans a.sub) n
    obtain ⟨g,f⟩ := mem_sdiff.mp q
    refine ⟨A i,?_,a.one i (mem_inter.mp m).1,b.one i (mem_inter.mp m).2⟩
    by_cases v : j ∈ U
    · exact Or.inr ⟨_,mem_sdiff.mpr ⟨g,fun y => f (mem_inter.mpr ⟨v,y⟩)⟩,k⟩
    exact Or.inl ⟨_,mem_sdiff.mpr ⟨g,v⟩,k⟩
  refine ⟨x,?_,l,t⟩
  obtain ⟨j,g,k⟩ := e
  by_cases v : j ∈ U
  · exact Or.inr ⟨_,mem_sdiff.mpr ⟨g,fun y => n ⟨_,mem_inter.mpr ⟨v,y⟩⟩⟩,k⟩
  exact Or.inl ⟨_,mem_sdiff.mpr ⟨g,v⟩,k⟩

end
end FastLDMI.Blocking.Route.Pipe
