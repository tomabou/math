import FastLDMI.Blocking.Pipe.Restrict

/-! An entry in a provisional register names only part of its color.
The full certificate may use earlier positions discovered downstream. -/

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

structure Bond (A : I → I → K) (S L W : Finset I) (x y : I → K) : Prop where
  first : Signal L x
  second : Signal L y
  proof : ∃ U, W ⊆ U ∧ Bound A S L U x y

namespace Bond

omit [Fintype I]

theorem make (a : Signal L x) (b : Signal L y) (d : Bound A S L U x y) :
    Bond A S L U x y :=
  ⟨a,b,_,Subset.rfl,d⟩

theorem refl (a : Signal L x) : Bond A S L ∅ x x :=
  make a a (Bound.simple a (Along.refl ..))

theorem sub (h : Bond A S L U x y) (m : V ⊆ U) : Bond A S L V x y := by
  obtain ⟨r,l,b⟩ := h.proof
  exact ⟨h.first,h.second,r,m.trans l,b⟩

theorem swap (h : Bond A S L U x y) : Bond A S L U y x := by
  obtain ⟨r,l,b⟩ := h.proof
  exact ⟨h.second,h.first,r,l,b.swap⟩

theorem join (h : Guide A S L) (a : Bond A S L U x y) (b : Bond A S L V y z) :
    Bond A S L (U ∪ V) x z := by
  obtain ⟨r,l,f⟩ := a.proof
  obtain ⟨s,m,g⟩ := b.proof
  exact ⟨a.first,b.second,r ∪ s,union_subset_union l m,f.join h g a.second⟩

theorem row (h : Guide A S L) (a : Bond A S L U (A i) y) (v : i ∈ L \ S) :
    Bond A S L (insert i U) (A i) y := by
  obtain ⟨r,l,f⟩ := a.proof
  exact ⟨a.first,a.second,insert i r,insert_subset_insert i l,f.row h v⟩

theorem named (h : Guide A S L) (a : Bond A S L U x y) (v : i ∈ U) :
    Bond A S L U (A i) y := by
  obtain ⟨r,l,p,d,_,s⟩ := a.proof
  exact ⟨h.field _ (d.sub (l v)),a.second,r,l,p,d,d.one _ (l v),s⟩

theorem at_top (a : Bond A S L U x y) : U ⊆ L \ S := by
  obtain ⟨r,l,p,d,_⟩ := a.proof
  exact l.trans d.sub

theorem rotate {m : K} (a : Bond A S L U x (y - m • x)) (v : Signal L y) :
    Bond A S L U x y := by
  obtain ⟨r,l,p,d,g,t⟩ := a.proof
  exact ⟨a.first,v,r,l,p,d,g,g.mix t⟩

theorem restore (a : Bond A S L U x y) (v : Signal L z)
    (e : ∀ i ∈ L \ U, y i = z i) :
    Bond A S L U x z := by
  obtain ⟨r,l,p,d,g,c,t⟩ := a.proof
  exact ⟨a.first,v,r,l,p,d,g,c,
    fun i m => (e i (sdiff_subset_sdiff Subset.rfl l m)).symm.trans (t _ m)⟩

theorem earlier (a : Bond A S H U x y) (m : Prefix A S L H)
    (x₀ : Blank (L \ H) x) (y₀ : Blank (L \ H) y) :
    Bond A S L U x y := by
  obtain ⟨r,l,d⟩ := a.proof
  exact ⟨a.first.mono m.sub,a.second.mono m.sub,r,l,m.certified x₀ y₀ d⟩

end Bond

namespace Bond

theorem closed (a : Bond A S L U x y) (h : Guide A S L) :
    Closed A S L x y := by
  obtain ⟨_,_,d⟩ := a.proof
  exact d.closed h

end Bond

end
end FastLDMI.Blocking.Route.Pipe
