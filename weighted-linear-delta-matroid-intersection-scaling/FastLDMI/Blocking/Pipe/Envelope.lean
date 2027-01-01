import FastLDMI.Blocking.Pipe.Cushion

/-! Computing the child envelopes, using only the first reply and the old palette. -/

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

variable {J : Finset I} {o : Arms.Dag.Order I}

namespace Lane
variable {b₀ b₁ b₂ : Lane I K}
omit [Fintype I]

variable [DecidableEq K] {t₀ t₁ t₂ : Tree I}

def envelope (A : I → I → K) (b : Lane I K) (φ : I → I) (k : I)
    (V W : Finset I) : Finset I × Finset I :=
  if A b.j k = 0 then
    if b.j ≤ φ k then (W,V) else (V,W)
  else (∅,W)

theorem Align.open (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (l : Palette A S L ψ) (v : Shadows (L \ S) φ ψ)
    (a : Valid (L \ S) H φ b₀) (c : Align A S L b₀ U V)
    (r : Splice b₀ A H k) :
    let p := envelope A b₀ φ k V (fiber (L \ S) ψ k)
    Align A S L (first (L \ S) φ A b₀ k) p.1 p.2 := by
  have t := g.later r.last.1
  have n := v.sub t (g.root t).1
  obtain ⟨p,d⟩ := l.valid _ t
  have e : Bound A S L (fiber (L \ S) ψ k) (A (φ k)) (A (φ k)) :=
    ⟨_,d,d.one _ n,d.one _ n⟩
  dsimp only [envelope,first]
  by_cases q : A b₀.j k = 0
  · simp only [q,if_true,pair]
    split
    · exact ⟨v.sub t,c.right,e,c.ry,h.field _ (g.roots _ t).1⟩
    exact ⟨c.right,v.sub t,c.ry,e,h.field _ a.mem⟩
  simp only [if_neg q]
  have b := (joins h g r).2.2.2.2.2 q
  exact ⟨empty_subset _,v.sub t,Bound.simple b (Along.refl ..),e,b⟩

theorem Align.close (h : Guide A S L) (a : Valid (L \ S) H φ b₀)
    (c : Align A S L b₀ U V) (d : Bound A S L R (A k) z)
    (s : W ⊆ R) (m : k ∈ W) :
    Align A S L (second A b₀ k W) (if A b₀.j k = 0 then U else V) R := by
  have n := s (at_pin m)
  unfold second
  split
  · exact ⟨c.left,s,c.lx,d.bind n n,c.lit⟩
  exact ⟨c.right,s,c.ry,d.bind n n,h.field _ a.mem⟩

end Lane
end
end FastLDMI.Blocking.Route.Pipe
