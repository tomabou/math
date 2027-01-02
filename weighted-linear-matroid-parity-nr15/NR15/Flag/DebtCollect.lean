import NR15.Flag.DebtPiece

/-! The least bill admits a cover whose size and total marked
mass together have that cost. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Debt
open NR53 Finset
open scoped Classical
variable {A B C D i j k l m n o p r s t u v w : ℕ}
variable {X Y Z : Rule} {q : ℕ → ℕ}


def cover (X : Rule) (o n : ℕ) (S : Finset Piece) :=
  (∀ d ∈ S, Piece.sound X d) ∧ ∀ i, o ≤ i → i < o+n → ∃ d ∈ S, d.spans i

theorem Bound.collect (h : Bound X A B o n k) :
    ∃ S : Finset Piece, cover X o n S ∧ ∑ d ∈ S, Piece.price A B d ≤ k := by
  induction h with
  | nil o =>
    exact ⟨∅,⟨by simp,fun i b g => False.elim (by omega)⟩,by simp⟩
  | single o =>
    let d : Piece := ⟨o,0,fun _ => 0⟩
    refine ⟨{d},⟨?_,fun i b g => ⟨d,mem_singleton_self _,Or.inl (show i = o by omega)⟩⟩,?_⟩
    · intro u a
      obtain rfl := mem_singleton.mp a
      exact .inl rfl
    simp [d,Piece.price,use]
  | @run o n q g =>
    let d : Piece := ⟨o,n,q⟩
    refine ⟨{d},⟨?_,fun i b g => ⟨d,mem_singleton_self _,Or.inr ⟨b,g⟩⟩⟩,?_⟩
    · intro u a
      obtain rfl := mem_singleton.mp a
      exact .inr g
    simp [d,Piece.price]
  | @app o a b i j _ _ ih ih' =>
    obtain ⟨S,⟨s,p⟩,t⟩ := ih
    obtain ⟨T,⟨s',p'⟩,t'⟩ := ih'
    refine ⟨S ∪ T,⟨?_,?_⟩,?_⟩
    · intro d m
      exact (mem_union.mp m).elim (s d) (s' d)
    · intro l u v
      by_cases b : l < o+a
      · obtain ⟨d,m,h⟩ := p l u b
        exact ⟨d,mem_union_left _ m,h⟩
      obtain ⟨d,m,h⟩ := p' l (le_of_not_gt b) (by omega)
      exact ⟨d,mem_union_right _ m,h⟩
    have e : (∑ d ∈ S ∪ T, Piece.price A B d) + (∑ d ∈ S ∩ T, Piece.price A B d) =
        (∑ d ∈ S, Piece.price A B d) + ∑ d ∈ T, Piece.price A B d := sum_union_inter
    omega

end NR15.Flag.Debt

