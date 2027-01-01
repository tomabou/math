import FastLDMI.Blocking.Pipe.OweClose

/-! An actually failed pair can safely commit all its provisional suffix merges. -/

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

theorem Ask.owed (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (a : Palette A S L ψ) (v : Shadows (L \ S) φ ψ)
    (p : Ask o (L \ S) H φ A x y t₀ U) (u : Bond A S L R x y) :
    Bond A S L U x y := by
  cases p with
  | done => exact u.sub (empty_subset _)
  | @fork k t₁ t₂ V W z p q =>
    have s : Joins S L x y k := joins h g (test_some z)
    have f := s.force h u
    have m := (test_some z).last.1
    have l := p.owed h g a v (Valid.start g m)
      (Owed.start h g a v s.1 (s.pending h u))
    have e := p.origin g m
    have b := (f.overlap h l (mem_insert_self k _) e).sub subset_union_right
    have r := q.owed h g a v (p.follow g m) (Owed.follow h b e)
    have n : k ∈ U := q.includes (by rw [follow_seats];exact e)
    exact (f.overlap h r (mem_insert_self k _) n).sub subset_union_right


theorem Ask.paid (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (a : Palette A S L ψ) (v : Shadows (L \ S) φ ψ)
    (p : Ask o (L \ S) H φ A x y t₀ U) (d : Bound A S L R x y) :
    ∃ W, R ∪ U ⊆ W ∧ Bound A S L W x y := by
  have s : U = ∅ ∨ Signal L x ∧ Signal L y := by
    cases p with
    | done => exact .inl rfl
    | fork z =>
      have j : ∃ k, Joins S L x y k := ⟨_,joins h g (test_some z)⟩
      obtain ⟨_,_,_,r,t,_⟩ := j
      exact .inr ⟨r,t⟩
  rcases s with e|⟨r,t⟩
  · exact ⟨_,by rw [e,union_empty],d⟩
  have b := Bond.make r t d
  exact ((b.loop h).join h (p.owed h g a v b)).proof

end Lane
end
end FastLDMI.Blocking.Route.Pipe
