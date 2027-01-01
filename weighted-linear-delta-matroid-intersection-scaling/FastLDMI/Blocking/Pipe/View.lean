import FastLDMI.Blocking.Pipe.PivotRule

/-! The precise first comparison is recovered regardless of the order in which the ordinary names were presented to the suffix pass. -/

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

theorem first_view
    (c : Receipt A S L (first (L \ S) φ A b₀ k).x (A (first (L \ S) φ A b₀ k).j)
      R U r₀) :
    Receipt A S L (A (φ k)) (residue b₀.screen (A b₀.j) k) R U r₀ := by
  by_cases e : A b₀.j k = 0
  · simp only [first,if_pos e,pair] at c
    simp only [residue,pivoting,waiting,if_pos e,lower_zero e]
    split at c
    · exact c
    exact c.swap
  simp only [first,if_neg e] at c
  simp only [residue,pivoting,waiting,if_neg e]
  exact c.swap

theorem initial_view
    (c : Receipt A S L (start (L \ S) φ x y k).x (A (start (L \ S) φ x y k).j)
      R U r₀) :
    Receipt A S L (A (φ k)) (residue x y k) R U r₀ := c.swap

theorem ordinary_view (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (a : Palette A S L ψ) (f : Shadows (L \ S) φ ψ)
    (m : k ∈ L \ S) (n : k ∈ U)
    (c : Receipt A S L (A (φ k)) z R U r₀) :
    Correct A S L (A k) z R
      (target L (fiber (L \ S) ψ k) (A k) r₀) := by
  obtain ⟨u,d⟩ := a.valid _ m
  have t := f.sub m (g.root m).1
  exact c.target h n ⟨_,d,d.one _ (self_fiber m),d.one _ t⟩
    (h.field _ (g.roots _ m).1) m

theorem secondary
    (c : Correct A S L (second A b₀ k U).x (A (second A b₀ k U).j) R r₀) :
    Correct A S L (A (pin U k)) (if A b₀.j k = 0 then b₀.x else A b₀.j) R r₀ := by
  unfold second at c
  split at c
  · next e => rw [if_pos e];exact c.swap
  next e => rw [if_neg e];exact c.swap

end Lane
end
end FastLDMI.Blocking.Route.Pipe
