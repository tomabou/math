import FastLDMI.Blocking.Pipe.Certified

/-! Two envelopes of a lane are known at entry. They can be larger than either provisional seat mask. -/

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

structure Align (A : I → I → K) (S L : Finset I) (b : Lane I K)
    (U V : Finset I) : Prop where
  left : b.l ⊆ U
  right : b.r ⊆ V
  lx : Bound A S L U b.x b.x
  ry : Bound A S L V (A b.j) (A b.j)
  lit : Signal L b.x

theorem Align.expand (h : Guide A S L) (a : Valid (L \ S) H φ b₀)
    (c : Align A S L b₀ U V) (w : Bound A S L W b₀.x (A b₀.j))
    (l : Palette A S L ψ) :
    Enclosed A S L (cluster (L \ S) ψ (U ∪ W ∪ V)) b₀ := by
  have d := (c.lx.join h w c.lit).join h c.ry (h.field _ a.mem)
  refine ⟨?_,d.normalize h l⟩
  exact (union_subset (c.left.trans (subset_union_left.trans subset_union_left))
    (c.right.trans subset_union_right)).trans (clustered d.cover)

theorem start_align (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (l : Palette A S L ψ) (v : Shadows (L \ S) φ ψ)
    (m : k ∈ L \ S) (t : Signal L (later (pivoting x y k) (waiting x y k) k)) :
    Align A S L (start (L \ S) φ x y k) ∅ (fiber (L \ S) ψ k) := by
  have n := v.sub m (g.root m).1
  obtain ⟨p,d⟩ := l.valid _ m
  exact ⟨empty_subset _,v.sub m,Bound.simple t (Along.refl ..),
    ⟨_,d,d.one _ n,d.one _ n⟩,t⟩

theorem follow_align (d : Bound A S L V (A k) z)
    (v : U ⊆ V) (m : k ∈ U) (t : Signal L (pivoting x y k)) :
    Align A S L (follow U x y k) ∅ V := by
  have n := v (at_pin m)
  exact ⟨empty_subset _,v,Bound.simple t (Along.refl ..),d.bind n n,t⟩

end Lane
end
end FastLDMI.Blocking.Route.Pipe
