import FastLDMI.Blocking.Pipe.Retint

/-! After a success, discarded positions cannot split the surviving
part of a color. The same operation works for a mere change of prefix. -/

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

variable {φ ψ : I → I}


theorem Palette.remains (o : Tri A) (b : Best A S L P x y)
    (d : Dual A S P x y D) (t : Evolve A B D S L P T R)
    (a : Palette A S L φ) :
    Palette B T R (renew (L \ S) (R \ T) φ) := by
  refine ⟨fun _ => renew_first,fun _ => renew_low,?_⟩
  intro i v
  by_cases m : i ∈ L \ S
  · rw [renew_in v m]
    obtain ⟨p,k⟩ := a.valid _ m
    have e : fiber (L \ S) φ i ∩ (R \ T) = fiber (L \ S) φ i ∩ R := by
      ext j
      rw [mem_inter,mem_inter,mem_sdiff]
      exact ⟨fun ⟨u,n,_⟩ => ⟨u,n⟩,
        fun ⟨u,n⟩ => ⟨u,n,t.type j (k.sub u)⟩⟩
    rw [e]
    obtain ⟨j,_,u⟩ := k.remains o b d t
      ⟨i,mem_inter.mpr ⟨self_fiber m,(mem_sdiff.mp v).1⟩⟩
    exact ⟨_,u⟩
  rw [renew_out v m]
  exact ⟨_,t.new.base v⟩

omit [Fintype I] in
theorem Palette.prefix (h : Guide A S L) (a : Palette A S L φ)
    (t : Prefix A S L H) :
    Palette A S H (renew (L \ S) (H \ S) φ) := by
  refine ⟨fun _ => renew_first,fun _ => renew_low,?_⟩
  intro i v
  have m := sdiff_subset_sdiff t.sub Subset.rfl v
  rw [renew_in v m]
  obtain ⟨p,k⟩ := a.valid _ m
  have e : fiber (L \ S) φ i ∩ (H \ S) = fiber (L \ S) φ i ∩ H := by
    ext j
    rw [mem_inter,mem_inter,mem_sdiff]
    exact ⟨fun ⟨u,n,_⟩ => ⟨u,n⟩,
      fun ⟨u,n⟩ => ⟨u,n,(mem_sdiff.mp (k.sub u)).2⟩⟩
  rw [e]
  exact ⟨_,k.crop h t ⟨i,mem_inter.mpr ⟨self_fiber m,(mem_sdiff.mp v).1⟩⟩⟩

end
end FastLDMI.Blocking.Route.Pipe
