import FastLDMI.Blocking.Pipe.Weights

/-! Amortized split count with respect to the suffix root reserve. -/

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

theorem Search.budget (g : Scheme T H φ B)
    (p : Search o T H φ B b₀ t₀ U) (a : Valid T H φ b₀) :
    t₀.splits + slot H U ≤ (anchors H φ t₀.visited).card + slot H b₀.Seats := by
  have e := p.count g a
  unfold slot anchors
  have c := p.inside g a
  by_cases v : U ⊆ H
  · have f : t₀.visited.image φ ⊆ H := by
      intro i m
      obtain ⟨j,r,rfl⟩ := mem_image.mp m
      exact v ((p.full a).fixed g (p.visit_subset g a r))
    rw [if_pos v,if_pos (p.includes.trans v),inter_eq_left.mpr f,e]
  rw [if_neg v]
  by_cases n : t₀.visited.Nonempty
  · have b := p.left_at_most_one g a
    have t := card_sdiff_add_card_inter (t₀.visited.image φ) H
    rw [if_pos (c n)]
    omega
  rw [not_nonempty_iff_eq_empty.mp n,image_empty,card_empty] at e
  omega

theorem Search.flow (g : Scheme T H φ B)
    (p : Search o T H φ B b₀ t₀ U) (a : Valid T H φ b₀) :
    t₀.splits + slot H U + (anchors H φ b₀.Seats).card ≤
      (anchors H φ U).card + slot H b₀.Seats := by
  have l := p.budget g a
  have r := anchors_union (H:=H) a.full (p.disjoint g a) ((p.bounds g a).1.trans g.later)
  rw [←p.report] at r
  omega

theorem Search.charge (g : Scheme T H φ B)
    (p : Search o T H φ B b₀ t₀ U) (a : Valid T H φ b₀) :
    t₀.splits + slot H U ≤ (anchors H φ U).card := by
  have l := p.flow g a
  have r := credit g a.full (mem_union_right _ a.early.1)
  omega

end Lane
end
end FastLDMI.Blocking.Route.Pipe
