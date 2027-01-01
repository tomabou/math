import FastLDMI.Blocking.Pipe.Below

/-! Comparisons restrict exactly to any predecessor-closed set.
This includes an earlier interval and a temporary opening schedule. -/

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


structure Prefix (A : I → I → K) (S L H : Finset I) : Prop where
  sub : H ⊆ L
  start : S ⊆ H
  cut : ∀ i ∈ H \ S, Blank (L \ H) (A i)

namespace Prefix

omit [Fintype I] in
theorem shrink (m : Prefix A S L H) (h : Guide A S L) : Guide A S H := by
  refine ⟨h.upper,m.start,fun _ a _ b => h.prior _ a _
    (sdiff_subset_sdiff m.sub Subset.rfl b),?_⟩
  intro i a
  obtain ⟨j,k,g⟩ := h.field i (sdiff_subset_sdiff m.sub Subset.rfl a)
  exact ⟨j,by_contra (fun n => g (m.cut _ a _ (mem_sdiff.mpr ⟨k,n⟩))),g⟩

omit [Fintype I] in
theorem ratio (_m : Prefix A S L H) (b : Blank (L \ H) x) (f : Along (H \ U) p x) :
    Along (L \ U) (erase (L \ H) p) x := by
  obtain ⟨c,t⟩ := f
  refine ⟨c,?_⟩
  intro i k
  by_cases v : i ∈ H
  · have n : i ∉ L \ H := fun q => (mem_sdiff.mp q).2 v
    rw [erase,if_neg n,t _ (mem_sdiff.mpr ⟨v,(mem_sdiff.mp k).2⟩)]
  have q := mem_sdiff.mpr ⟨(mem_sdiff.mp k).1,v⟩
  rw [erase,if_pos q,b i q,mul_zero]

omit [Fintype I] in
theorem rise (m : Prefix A S L H) (a : Dye A S H U p) :
    Dye A S L U (erase (L \ H) p) := by
  refine ⟨a.sub.trans (sdiff_subset_sdiff m.sub Subset.rfl),?_,
    fun i n => m.ratio (m.cut _ (a.sub n)) (a.one _ n)⟩
  obtain ⟨i,v,n⟩ := a.lit
  refine ⟨i,sdiff_subset_sdiff m.sub Subset.rfl v,?_⟩
  have h : i ∉ L \ H := fun k => (mem_sdiff.mp k).2 (mem_sdiff.mp v).1
  rwa [erase,if_neg h]

omit [Fintype I] in
theorem certified (m : Prefix A S L H) (x₀ : Blank (L \ H) x) (y₀ : Blank (L \ H) y)
    (a : Bound A S H U x y) : Bound A S L U x y := by
  obtain ⟨p,d,v,k⟩ := a
  exact ⟨_,m.rise d,m.ratio x₀ v,m.ratio y₀ k⟩

theorem support (m : Prefix A S L H) (o : Tri A)
    (x₀ : Blank (L \ H) x) (y₀ : Blank (L \ H) y)
    (l : P ⊆ L) (b : Works A S P x y) : P ⊆ H := by
  by_contra e
  have u := sdiff_nonempty.mpr e
  let i := (P \ H).max' u
  have n : i ∈ P \ H := max'_mem _ u
  have g := sdiff_subset_sdiff l Subset.rfl n
  rcases b.kill (mem_sdiff.mp n).1 with ⟨j,k,t⟩|t|t
  · by_cases r : j ∈ H
    · exact t (m.cut j (mem_sdiff.mpr ⟨r,(mem_sdiff.mp k).2⟩) i g)
    exact t (o j i (le_max' _ _ (mem_sdiff.mpr ⟨(mem_sdiff.mp k).1,r⟩)))
  · exact t (x₀ _ g)
  exact t (y₀ _ g)

theorem best (m : Prefix A S L H) (o : Tri A)
    (x₀ : Blank (L \ H) x) (y₀ : Blank (L \ H) y)
    (a : Best A S H P x y) : Best A S L P x y :=
  ⟨a.1.trans m.sub,a.2.1,fun _ n w => a.2.2 _ (m.support o x₀ y₀ n w) w⟩

end Prefix

end
end FastLDMI.Blocking.Route.Pipe
