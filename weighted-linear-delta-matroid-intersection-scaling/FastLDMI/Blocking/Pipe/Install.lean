import FastLDMI.Blocking.Pipe.Proof

/-! Admitting a new numerical name does not presuppose nonzero entries in any particular row. The incoming name carries an explicitly checked signal. -/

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

def add (b : Memo X I K) (a : X) (x : I → K) : Memo X I K :=
  { used := insert a b.used
    val := Function.update b.val a x
    key := Function.update b.key a a
    mask := Function.update b.mask a ∅ }

omit [LinearOrder I] [Field K] in
theorem new_name : Names (b₀.add a₁ x) a₁ x := by
  simp [Names,add]

omit [LinearOrder I] [Field K] in
theorem own_hold : (b₀.add a₁ x).hold a₁ = ∅ := by
  simp [hold,add]

theorem old (g : Valid A S L b₀) (f : a₁ ∉ b₀.used) (v : a₂ ∈ b₀.used) :
    (b₀.add a₁ x).val a₂ = b₀.val a₂ ∧
    (b₀.add a₁ x).key a₂ = b₀.key a₂ ∧
    (b₀.add a₁ x).hold a₂ = b₀.hold a₂ := by
  have q : a₂ ≠ a₁ := ne_of_mem_of_not_mem v f
  have e : b₀.key a₂ ≠ a₁ := ne_of_mem_of_not_mem (g.backed _ v) f
  simp [hold,add,q,e]

theorem Valid.add (g : Valid A S L b₀) (f : a₁ ∉ b₀.used)
    (s : Signal L x) : Valid A S L (b₀.add a₁ x) := by
  refine ⟨?_,?_,?_⟩
  · intro i m
    rcases mem_insert.mp m with rfl|v
    · simp [Memo.add]
    rw [(old g f v).2.1]
    exact mem_insert_of_mem (g.backed _ v)
  · intro i m
    rcases mem_insert.mp m with rfl|v
    · simpa [Memo.add] using s
    rw [(old g f v).1]
    exact g.lit _ v
  intro i m j n e
  rcases mem_insert.mp m with rfl|v <;> rcases mem_insert.mp n with rfl|u
  · simp only [Memo.add,hold,Function.update_self]
    exact Bound.simple s (Along.refl ..)
  · rw [(old g f u).2.1] at e
    simp only [Memo.add,Function.update_self] at e
    exact (f (e.symm ▸ g.backed _ u)).elim
  · rw [(old g f v).2.1] at e
    simp only [Memo.add,Function.update_self] at e
    exact (f (e ▸ g.backed _ v)).elim
  rw [(old g f v).2.1,(old g f u).2.1] at e
  rw [(old g f v).2.2,(old g f v).1,(old g f u).1]
  exact g.bound _ v _ u e

end Memo
end
end FastLDMI.Blocking.Route.Pipe
