import FastLDMI.Blocking.Pipe.Receipt

/-! Replay restores provisional masks on any failed lane. Only actually traversed rows are claimed on a success. -/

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

variable {r₀ r₁ r₂ : Reply I K} {π₀ : Plan I K}

namespace Lane
variable {b₀ b₁ b₂ : Lane I K}
variable [DecidableEq K] {t₀ t₁ t₂ : Tree I}

theorem Search.receipt (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (a : Valid (L \ S) H φ b₀) (l : Palette A S L ψ)
    (f : Shadows (L \ S) φ ψ) (c : Align A S L b₀ U V)
    (p : Search o (L \ S) H φ A b₀ t₀ W)
    (r : Correct A S L b₀.x (A b₀.j) R r₀) :
    Receipt A S L b₀.x (A b₀.j) R W (cover (L \ S) ψ U V r₀) := by
  cases r₀ with
  | win π => exact ⟨r,fun _ e => by contradiction⟩
  | loss D =>
    have w := c.expand h a r.2 l
    have u := p.inscribed h g (f.full cluster_full) w a
    have n : U ∪ D ∪ V ⊆ L \ S :=
      union_subset (union_subset c.lx.cover r.2.cover) c.ry.cover
    refine ⟨⟨r.1.trans ((subset_union_right.trans subset_union_left).trans (clustered n)),w.2⟩,?_⟩
    intro E z
    obtain rfl := Reply.loss.inj z
    exact u

theorem Ask.receipt (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (l : Palette A S L ψ) (f : Shadows (L \ S) φ ψ)
    (p : Ask o (L \ S) H φ A x y t₀ W)
    (r : Correct A S L x y R r₀) :
    Receipt A S L x y R W (cover (L \ S) ψ ∅ ∅ r₀) := by
  cases r₀ with
  | win π => exact ⟨r,fun _ e => by contradiction⟩
  | loss D =>
    have w := p.normalize h g l f r.2
    simp only [cover,empty_union,union_empty]
    refine ⟨⟨r.1.trans (subset_union_left.trans w.1),w.2.1⟩,?_⟩
    intro E z
    obtain rfl := Reply.loss.inj z
    exact subset_union_right.trans w.1

end Lane
end
end FastLDMI.Blocking.Route.Pipe
