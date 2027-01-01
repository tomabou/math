import FastLDMI.Blocking.Pipe.OweSplit

/-! Both possible orientations of the first child preserve a color debt. -/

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

theorem Owed.next (h : Guide A S L) (u : Owed A S L b₀ b₀.Seats)
    (s : Joins S L b₀.screen (A b₀.j) k)
    (g : Scheme (L \ S) H φ A) (a : Palette A S L ψ)
    (v : Shadows (L \ S) φ ψ) :
    Owed A S L b₀ (b₀.Seats ∪ fiber (L \ S) φ k) := by
  have e := v.entry h a g s.1
  have r := (u.pivot h s)
  refine Bond.extend h r e (mem_insert_self k _) (self_fiber s.1) ?_
  exact union_subset_union (subset_insert _ _) Subset.rfl

theorem Owed.first (h : Guide A S L) (u : Owed A S L b₀ b₀.Seats)
    (s : Joins S L b₀.screen (A b₀.j) k)
    (g : Scheme (L \ S) H φ A) (a : Palette A S L ψ)
    (v : Shadows (L \ S) φ ψ) (c : Valid (L \ S) H φ b₀) :
    Owed A S L (first (L \ S) φ A b₀ k) (first (L \ S) φ A b₀ k).Seats := by
  have q := u.next h s g a v
  have m : φ k ∈ b₀.Seats ∪ fiber (L \ S) φ k :=
    mem_union_right _ ((g.root s.1).1)
  have n : b₀.j ∈ b₀.Seats ∪ fiber (L \ S) φ k :=
    mem_union_left _ (mem_union_right _ c.early.1)
  have t := q.other h m n
  by_cases e : A b₀.j k = 0
  · simp only [Lane.first,if_pos e,pair]
    split
    · exact t.sub (union_subset subset_union_right
        (subset_union_right.trans subset_union_left))
    exact t.swap.sub (union_subset (subset_union_right.trans subset_union_left)
      subset_union_right)
  have z := s.pending h (u.blank s.2.2.1)
  simp only [pivoting,waiting,if_neg e] at z
  have y := v.entry h a g s.1
  simp only [Lane.first,if_neg e,Seats,empty_union]
  exact (z.swap.join h y.swap).sub subset_union_right

end Lane
end
end FastLDMI.Blocking.Route.Pipe
