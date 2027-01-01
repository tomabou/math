import FastLDMI.Blocking.Pipe.Overlap

/-! An unresolved lane inside a failed request carries a single debt through both children. -/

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

def Owed (A : I → I → K) (S L : Finset I) (b : Lane I K) (U : Finset I) :=
  Bond A S L U b.x (A b.j)

theorem Owed.start (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (a : Palette A S L ψ) (v : Shadows (L \ S) φ ψ)
    (m : i ∈ L \ S) (b : Bond A S L U (A i) (later (pivoting x y i) (waiting x y i) i)) :
    Owed A S L (start (L \ S) φ x y i) (start (L \ S) φ x y i).Seats := by
  rw [start_seats]
  exact (b.swap.join h (v.entry h a g m).swap).sub subset_union_right

theorem Owed.follow (h : Guide A S L) (u : Bond A S L U x y)
    (m : k ∈ U) : Owed A S L (follow U x y k) (follow U x y k).Seats := by
  rw [follow_seats]
  have r := (pin_minimal m).1
  unfold Owed Lane.follow
  dsimp
  unfold pivoting
  split
  · exact u.reached h r
  exact u.swap.reached h r

omit [DecidableEq K] in
theorem Owed.merge (h : Guide A S L) (u : Owed A S L b₀ U)
    (w : Owed A S L b₁ V) (m : k ∈ U) (n : k ∈ V) :
    Owed A S L b₀ (U ∪ V) := Bond.overlap h u w m n

omit [DecidableEq K] in
theorem Owed.smaller (u : Owed A S L b₀ U) (n : V ⊆ U) :
    Owed A S L b₀ V := Bond.sub u n

omit [DecidableEq K] in
theorem Owed.other (h : Guide A S L) (u : Owed A S L b₀ U)
    (n : k ∈ U) (m : i ∈ U) :
    Bond A S L U (A k) (A i) := Bond.endpoint h u n m

end Lane
end
end FastLDMI.Blocking.Route.Pipe
