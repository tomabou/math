import FastLDMI.Blocking.Pipe.Unsuppress

/-! Common rule for the first and second recursive outcomes. The second continuation restores the residual directly from the chosen representative. -/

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

def residue (x y : I → K) (i : I) :=
  later (pivoting x y i) (waiting x y i) i

omit [Fintype I] in
theorem Joins.lead (a : Joins S L x y i) : Signal L (pivoting x y i) := by
  unfold pivoting
  split
  · exact a.2.2.1
  exact a.2.2.2.1

omit [Fintype I] in
theorem Joins.tail (a : Joins S L x y i) : Signal L (residue x y i) := by
  unfold residue pivoting waiting
  split
  · next e => exact (a.2.2.2.2.1 e).2
  next e => exact a.2.2.2.2.2 e

omit [Fintype I] in
theorem Joins.tip (a : Joins S L x y i) :
    Tip S L (pivoting x y i) (residue x y i) i := by
  unfold residue pivoting waiting
  split
  · next e => exact last_later a.1 (a.2.2.2.2.1 e).1 a.2.1
  next e =>
    have l := a.2.1
    exact last_later a.1 e ⟨l.1,l.2.1.symm,fun _ m n => l.2.2 _ m n.symm⟩

theorem Joins.success (h : Guide A S L) (a : Joins S L x y i)
    (r : Correct A S L (A i) (residue x y i) R (.win π₀)) (q : Arms.Dag.Top R i) :
    Correct A S L x y (insert i R) (.win (.add i π₀)) :=
  Correct.rotate (k:=i) (Correct.first h a.tip r q)

theorem Joins.resume (h : Guide A S L) (a : Joins S L x y i)
    (r : Correct A S L (A i) (residue x y i) R (.loss W))
    (m : i ∈ W) (n : j ∈ W)
    (u : Correct A S L (A j) z V r₀)
    (t : ∀ k ∈ L \ W, z k = pivoting x y i k) :
    Correct A S L x y (insert i (R ∪ V))
      (revise L W (residue x y i) r₀) := by
  have b : Bound A S L W (residue x y i) (A j) := (r.2.member n).swap
  have s := u.revise h b (h.field _ (b.cover n)) a.tail t
  apply Correct.rotate (k:=i)
  exact s.swap.down (insert_subset (mem_union_left _ m)
    (union_subset_union r.1 Subset.rfl))

end Lane
end
end FastLDMI.Blocking.Route.Pipe
