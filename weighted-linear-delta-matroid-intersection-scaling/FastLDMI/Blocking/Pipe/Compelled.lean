import FastLDMI.Blocking.Pipe.Complete

/-! Every split encountered in a skipped suffix subtree lies in the normalized, literal mask of its true failed request. -/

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

theorem Joins.compelled (h : Guide A S L) (j : Joins S L x y i)
    (d : Bound A S L U x y) :
    i ∈ U ∧ Bound A S L U (A i) (later (pivoting x y i) (waiting x y i) i) := by
  obtain ⟨p,f,r,t⟩ := d
  obtain ⟨m,l,_,_,v,w⟩ := j
  unfold pivoting waiting
  split
  · next e =>
    obtain ⟨a,b,c⟩ := split_forced h f r t m (v e).1 l (v e).2
    exact ⟨a,_,f,b,c⟩
  next e =>
    have u : Last L (offer y) (offer x) i :=
      ⟨l.1,l.2.1.symm,fun _ s q => l.2.2 _ s q.symm⟩
    obtain ⟨a,b,c⟩ := split_forced h f t r m e u (w e)
    exact ⟨a,_,f,b,c⟩

def Enclosed (A : I → I → K) (S L U : Finset I) (b : Lane I K) :=
  b.Seats ⊆ U ∧ Bound A S L U b.x (A b.j)

theorem Enclosed.step (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (v : Full (L \ S) φ U) (e : Enclosed A S L U b₀)
    (r : Splice b₀ A H k) :
    k ∈ U ∧ fiber (L \ S) φ k ⊆ U ∧
    Bound A S L U (A k) (later (pivoting b₀.screen (A b₀.j) k)
      (waiting b₀.screen (A b₀.j) k) k) := by
  have x : Bound A S L U b₀.screen (A b₀.j) :=
    e.2.trim (subset_union_right.trans e.1)
  obtain ⟨m,t⟩ := (joins h g r).compelled h x
  exact ⟨m,v.2 _ m,t⟩

end Lane
end
end FastLDMI.Blocking.Route.Pipe
