import FastLDMI.Blocking.Pipe.Compelled

/-! Closing a skipped comparison in place. The mask need not change as the two planned children are traversed. -/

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

theorem Enclosed.open (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (v : Full (L \ S) φ U) (e : Enclosed A S L U b₀)
    (a : Valid (L \ S) H φ b₀) (r : Splice b₀ A H k) :
    Enclosed A S L U (first (L \ S) φ A b₀ k) := by
  obtain ⟨m,t,b⟩ := e.step h g v r
  have q := v.fixed g m
  have n : b₀.j ∈ U := e.1 (mem_union_right _ a.early.1)
  have l : b₀.r ⊆ U := subset_union_right.trans e.1
  constructor
  · rw [first_seats]
    split
    · exact union_subset t l
    exact union_subset t (empty_subset _)
  by_cases z : A b₀.j k = 0
  · simp only [first,if_pos z,pair]
    split
    · exact e.2.bind q n
    exact e.2.bind n q
  simp only [pivoting,waiting,if_neg z] at b
  simp only [first,if_neg z]
  exact (b.member q).swap

theorem Enclosed.close (e : Enclosed A S L U b₀)
    (a : Valid (L \ S) H φ b₀) (m : k ∈ V) (v : V ⊆ U) :
    Enclosed A S L U (second A b₀ k V) := by
  have q := v (at_pin m)
  have n := e.1 (mem_union_right _ a.early.1)
  unfold second
  split
  · exact ⟨union_subset (subset_union_left.trans e.1) v,(e.2.swap.member q).swap⟩
  exact ⟨union_subset (subset_union_right.trans e.1) v,e.2.bind n q⟩

theorem Search.inscribed (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (v : Full (L \ S) φ U) (e : Enclosed A S L U b₀)
    (a : Valid (L \ S) H φ b₀) (p : Search o (L \ S) H φ A b₀ t₀ W) :
    W ⊆ U := by
  induction p with
  | done => exact e.1
  | @fork b k t₁ t₂ V W z l q ih jh =>
    have r : Splice b A H k := test_some z
    have m : k ∈ V := l.includes (first_lower (self_fiber (g.later r.last.1)))
    have d := ih (e.open h g v a r) (a.open g r)
    have f := jh (e.close a m d) (l.valid_second g a r)
    exact union_subset e.1 f

end Lane
end
end FastLDMI.Blocking.Route.Pipe
