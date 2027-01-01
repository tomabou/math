import FastLDMI.Blocking.Pipe.Owed

/-! A conducting split necessarily joins the current debt to its new pivot's whole class. -/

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

def Joins (S L : Finset I) (x y : I → K) (i : I) :=
  i ∈ L \ S ∧ Last L (offer x) (offer y) i ∧ Signal L x ∧ Signal L y ∧
  (y i = 0 → x i ≠ 0 ∧ Signal L (later x y i)) ∧
  (y i ≠ 0 → Signal L (later y x i))

omit [DecidableEq K] in
theorem joins (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (r : Split H x y i) : Joins S L x y i := by
  have t : H ⊆ L := g.later.trans sdiff_subset
  have n := g.later r.last.1
  have l : Last L (offer x) (offer y) i := by
    refine ⟨t r.last.1,r.last.2.1,?_⟩
    intro j m e
    by_cases b : j ∈ H
    · exact r.last.2.2 _ b e
    by_cases d : j ∈ S
    · exact (h.prior j d i n).le
    exact le_of_not_ge fun q => b (g.final _ r.last.1 _ (mem_sdiff.mpr ⟨m,d⟩) q)
  refine ⟨n,l,r.nonzero.1.mono t,r.nonzero.2.mono t,?_,?_⟩
  · intro v
    rcases r with ⟨_,q⟩|q
    · exact ⟨q.2.1,q.2.2.mono t⟩
    exact (q.2.1 v).elim
  intro v
  rcases r with ⟨w,_⟩|q
  · exact (v w).elim
  exact q.2.2.mono t

theorem Joins.force (h : Guide A S L) (j : Joins S L x y i)
    (b : Bond A S L U x y) : Bond A S L (insert i U) x y := by
  obtain ⟨m,l,_,_,p,q⟩ := j
  by_cases e : y i = 0
  · exact (b.forced h m (p e).1 l (p e).2).2
  have r : Last L (offer y) (offer x) i :=
    ⟨l.1,l.2.1.symm,fun k v q => l.2.2 _ v q.symm⟩
  exact (b.swap.forced h m e r (q e)).2.swap

theorem Joins.pending (h : Guide A S L) (j : Joins S L x y i)
    (b : Bond A S L U x y) :
    Bond A S L (insert i U) (A i) (later (pivoting x y i) (waiting x y i) i) := by
  obtain ⟨m,l,_,_,p,q⟩ := j
  unfold pivoting waiting
  split
  · next e => exact (b.forced h m (p e).1 l (p e).2).1
  next e =>
    have r : Last L (offer y) (offer x) i :=
      ⟨l.1,l.2.1.symm,fun k v q => l.2.2 _ v q.symm⟩
    exact (b.swap.forced h m e r (q e)).1

omit [DecidableEq K] in
theorem Owed.blank (u : Owed A S L b₀ b₀.Seats)
    (s : Signal L b₀.screen) : Bond A S L b₀.Seats b₀.screen (A b₀.j) := by
  refine Bond.same_outside u s (V:=b₀.r) subset_union_right ?_
  intro i m
  simp [screen,erase,(mem_sdiff.mp m).2]

theorem Owed.pivot (h : Guide A S L) (u : Owed A S L b₀ b₀.Seats)
    (s : Joins S L b₀.screen (A b₀.j) k) :
    Owed A S L b₀ (insert k b₀.Seats) := by
  have z := s.force h (u.blank s.2.2.1)
  refine z.same_outside (Bond.first u) (V:=b₀.r) (subset_union_right.trans (subset_insert _ _)) ?_
  intro i m
  simp [screen,erase,(mem_sdiff.mp m).2]

end Lane
end
end FastLDMI.Blocking.Route.Pipe
