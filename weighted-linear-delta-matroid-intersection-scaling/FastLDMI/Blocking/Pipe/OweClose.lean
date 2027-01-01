import FastLDMI.Blocking.Pipe.OweOpen

/-! The actual failure color can contain earlier names absent from the provisional request. -/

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

theorem Owed.after_first (h : Guide A S L) (u : Owed A S L b₀ b₀.Seats)
    (s : Joins S L b₀.screen (A b₀.j) k) (w : Owed A S L b₁ U)
    (m : k ∈ U) : Owed A S L b₀ (b₀.Seats ∪ U) := by
  exact ((u.pivot h s).merge h w (mem_insert_self _ _) m).smaller
    (union_subset_union (subset_insert _ _) Subset.rfl)

theorem Owed.second (h : Guide A S L) (u : Owed A S L b₀ b₀.Seats)
    (s : Joins S L b₀.screen (A b₀.j) k) (w : Owed A S L b₁ U)
    (m : k ∈ U) (c : Valid (L \ S) H φ b₀) :
    Owed A S L (second A b₀ k U) (second A b₀ k U).Seats := by
  have r := u.after_first h s w m
  have t : pin U k ∈ b₀.Seats ∪ U := mem_union_right _ (pin_minimal m).1
  have n : b₀.j ∈ b₀.Seats ∪ U := mem_union_left _ (mem_union_right _ c.early.1)
  unfold Lane.second
  split
  · exact (Bond.reached h r t).sub (union_subset_union subset_union_left Subset.rfl)
  exact (r.other h n t).sub (union_subset_union subset_union_right Subset.rfl)

theorem Search.owed (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (a : Palette A S L ψ) (v : Shadows (L \ S) φ ψ)
    (p : Search o (L \ S) H φ A b₀ t₀ U) (c : Valid (L \ S) H φ b₀)
    (u : Owed A S L b₀ b₀.Seats) : Owed A S L b₀ U := by
  induction p with
  | done => exact u
  | @fork b k t₁ t₂ V W z p q ih jh =>
    have r : Splice b A H k := test_some z
    have s := joins h g r
    have l := ih (c.open g r) (u.first h s g a v c)
    have m : k ∈ V := p.includes (first_lower (self_fiber s.1))
    have d := jh (p.valid_second g c r) (u.second h s l m c)
    have w : k ∈ W := q.includes (by rw [second_seats];exact mem_union_right _ m)
    exact u.after_first h s d w

end Lane
end
end FastLDMI.Blocking.Route.Pipe
