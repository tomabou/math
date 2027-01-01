import FastLDMI.Blocking.Pipe.Combine

/-! Failure certificates, in their transferable form. -/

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

theorem Dye.join (h : Guide A S L) (a : Dye A S L U p)
    (b : Dye A S L V r) (e : Signal L x)
    (l : Along (L \ U) p x) (t : Along (L \ V) r x) :
    ∃ y, Dye A S L (U ∪ V) y ∧
      Along (L \ (U ∪ V)) y p ∧ Along (L \ (U ∪ V)) y r := by
  have al := sdiff_subset_sdiff (Subset.rfl (s:=L)) (subset_union_left (s₁:=U) (s₂:=V))
  have ar := sdiff_subset_sdiff (Subset.rfl (s:=L)) (subset_union_right (s₁:=U) (s₂:=V))
  suffices ∃ y, Signal (L \ (U ∪ V)) y ∧
      Along (L \ (U ∪ V)) y p ∧ Along (L \ (U ∪ V)) y r by
    obtain ⟨y,o,m,n⟩ := this
    refine ⟨y,⟨union_subset a.sub b.sub,o,?_⟩,m,n⟩
    intro i g
    exact (mem_union.mp g).elim (fun k => m.chain (a.sub_left k)) (fun k => n.chain (b.sub_right k))
  have d := a.remainder h b
  by_cases u : Signal (L \ (U ∪ V)) p
  · refine ⟨p,u,Along.refl ..,?_⟩
    by_cases v : Signal (L \ (U ∪ V)) r
    · obtain ⟨y,g,q,k⟩ := a.common h b e l t
      rcases g with z|z
      · exact (((k.sub ar).chain ((q.rev z).sub al)).rev u)
      exact (q.sub al).chain ((k.rev z).sub ar)
    exact Along.zero v
  exact ⟨r,d.resolve_left u,Along.zero u,Along.refl ..⟩

def Bound (A : I → I → K) (S L U : Finset I) (x y : I → K) :=
  ∃ p, Dye A S L U p ∧ Along (L \ U) p x ∧ Along (L \ U) p y

theorem Bound.swap (b : Bound A S L U x y) : Bound A S L U y x := by
  obtain ⟨p,f,q,w⟩ := b
  exact ⟨p,f,w,q⟩

theorem Bound.join (h : Guide A S L) (a : Bound A S L U x y)
    (b : Bound A S L V y z) (e : Signal L y) :
    Bound A S L (U ∪ V) x z := by
  obtain ⟨p,a,l,t⟩ := a
  obtain ⟨r,b,m,n⟩ := b
  obtain ⟨y,c,j,k⟩ := a.join h b e t m
  exact ⟨y,c,j.chain (l.sub (sdiff_subset_sdiff Subset.rfl subset_union_left)),
    k.chain (n.sub (sdiff_subset_sdiff Subset.rfl subset_union_right))⟩

theorem Bound.simple (a : Signal L x) (e : Along L x y) :
    Bound A S L ∅ x y := by
  refine ⟨x,⟨empty_subset _,by rwa [sdiff_empty],by simp⟩,Along.refl ..,e.sub sdiff_subset⟩

theorem Bound.row (h : Guide A S L) (m : i ∈ L \ S)
    (e : Bound A S L U (A i) y) :
    Bound A S L (insert i U) (A i) y := by
  rw [← singleton_union]
  exact Bound.join h ⟨_,h.base m,Along.refl ..,Along.refl ..⟩ e (h.field _ m)

end
end FastLDMI.Blocking.Route.Pipe
