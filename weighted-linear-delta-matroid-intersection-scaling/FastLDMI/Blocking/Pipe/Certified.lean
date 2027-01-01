import FastLDMI.Blocking.Pipe.Inside

/-! The provisional palette can advance entirely from the current mask and its normalization by previously confirmed roots. -/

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

theorem Ask.inscribed (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (v : Full (L \ S) φ U) (d : Bound A S L U x y)
    (p : Ask o (L \ S) H φ A x y t₀ W) : W ⊆ U := by
  cases p with
  | done => exact empty_subset _
  | @fork k t₁ t₂ V W z l q =>
    have j := joins h g (test_some z)
    obtain ⟨m,b⟩ := j.compelled h d
    have n := (test_some z).last.1
    have e : Enclosed A S L U (start (L \ S) φ x y k) := by
      refine ⟨?_,(b.member (v.fixed g m)).swap⟩
      rw [start_seats]
      exact v.2 _ m
    have w := l.inscribed h g v e (Valid.start g n)
    have r := w (at_pin (l.origin g n))
    refine q.inscribed h g v ?_ (l.follow g n)
    refine ⟨by rw [follow_seats];exact w,?_⟩
    simp only [follow,pivoting]
    split
    · exact (d.swap.member r).swap
    exact (d.member r).swap

theorem Ask.normalize (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (a : Palette A S L ψ) (v : Shadows (L \ S) φ ψ)
    (p : Ask o (L \ S) H φ A x y t₀ U) (d : Bound A S L R x y) :
    R ∪ U ⊆ cluster (L \ S) ψ R ∧
    Bound A S L (cluster (L \ S) ψ R) x y ∧
    Palette A S L (repaint (cluster (L \ S) ψ R) ψ) ∧
    Shadows (L \ S) (repaint U φ) (repaint (cluster (L \ S) ψ R) ψ) := by
  have b := d.normalize h a
  have f := p.inscribed h g (v.full cluster_full) b
  refine ⟨union_subset (clustered d.cover) f,b,?_,?_⟩
  · obtain ⟨_,u,_⟩ := d
    exact a.merge h u
  refine Shadows.same g (v.chain cluster_full.merges) (p.full g) ?_
  exact fun i m j n => repaint_eq (f m) (f n)

end Lane
end
end FastLDMI.Blocking.Route.Pipe
