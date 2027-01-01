import FastLDMI.Blocking.Pipe.Memo

/-! Each join relabels a single class and updates one mask. Two vector names can coincide before a join. -/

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

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}
omit [Fintype I]

variable [DecidableEq X]

def joined (b : Memo X I K) (a c : X) (U : Finset I) :=
  b.hold a ∪ U ∪ b.hold c

def link (b : Memo X I K) (a c : X) (U : Finset I) : Memo X I K :=
  { b with
    key := fun d => if b.key d = b.key c then b.key a else b.key d
    mask := fun e => if e = b.key a then b.joined a c U else b.mask e }

omit [Field K] in
omit [DecidableEq X] in
theorem in_join : i ∈ b₀.joined a₁ a₂ U ↔
    i ∈ b₀.hold a₁ ∨ i ∈ U ∨ i ∈ b₀.hold a₂ := by
  simp [joined]

omit [Field K] in
theorem hit :
    (b₀.link a₁ a₂ U).key a₃ = b₀.key a₁ ↔
      b₀.key a₃ = b₀.key a₁ ∨ b₀.key a₃ = b₀.key a₂ := by
  simp only [link]
  split <;> grind

theorem joined_key :
    (b₀.link a₁ a₂ U).key a₁ = (b₀.link a₁ a₂ U).key a₂ :=
  (hit.mpr (.inl rfl)).trans (hit.mpr (.inr rfl)).symm

theorem inside (n : b₀.key a₃ = b₀.key a₁ ∨ b₀.key a₃ = b₀.key a₂) :
    (b₀.link a₁ a₂ U).hold a₃ = b₀.joined a₁ a₂ U := by
  rw [hold,hit.mpr n]
  exact if_pos rfl

theorem outside (e : (b₀.link a₁ a₂ U).key a₃ ≠ b₀.key a₁) :
    (b₀.link a₁ a₂ U).key a₃ = b₀.key a₃ ∧
      (b₀.link a₁ a₂ U).hold a₃ = b₀.hold a₃ := by
  obtain ⟨x,y⟩ := not_or.mp (mt hit.mpr e)
  simp [hold,link,x,y]

theorem belongs : b₀.hold a₃ ⊆ (b₀.link a₁ a₂ U).hold a₃ := by
  by_cases e : (b₀.link a₁ a₂ U).key a₃ = b₀.key a₁
  · rw [inside (hit.mp e)]
    rcases hit.mp e with r|r
    · rw [hold,r];exact subset_union_left.trans subset_union_left
    rw [hold,r];exact subset_union_right
  exact subset_of_eq (outside e).2.symm

end Memo
end
end FastLDMI.Blocking.Route.Pipe
