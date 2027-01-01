import FastLDMI.Blocking.Pipe.Reset

/-! A DFS result with an anchor in the earlier interval. A failed edge extends the anchor's current mask. A winning edge returns an outstanding reconstruction plan. -/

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

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

def response (b : Memo X I K) (a : X) : Option (Plan I K) → Reply I K
  | none => .loss (b.hold a)
  | some v => .win v

def Answer (A : I → I → K) (S L : Finset I) (b : Memo X I K)
    (a : X) (x y : I → K) (R : Finset I) (ans : Option (Plan I K)) :=
  Correct A S L x y R (response b a ans)

def Settles (A : I → I → K) (S L : Finset I) (b : Memo X I K)
    (a c : X) (x y : I → K) (R : Finset I) (ans : Option (Plan I K)) :=
  match ans with
  | none => b.key a = b.key c ∧ R ⊆ b.hold c
  | some p => Won A S L x y R p

theorem Settles.answer (g : Valid A S L b₀) (n : Names b₀ a₁ x)
    (m : Names b₀ a₂ y) (p : Settles A S L b₀ a₁ a₂ x y R ans) :
    Answer A S L b₀ a₂ x y R ans := by
  cases ans with
  | none => exact ⟨p.2,(g.known m n p.1.symm).swap⟩
  | some => exact p

theorem Settles.swap (p : Settles A S L b₀ a₁ a₂ x y R ans) :
    Settles A S L b₀ a₂ a₁ y x R ans := by
  cases ans with
  | none => exact ⟨p.1.symm,by rw [hold,p.1];exact p.2⟩
  | some => exact Won.swap p

theorem Answer.pass (x₀ : Names b₀ a₁ x) (y₀ : Names b₀ a₂ y)
    (h : Guide A S L) (g : Valid A S L b₀)
    (p : Answer A S L b₀ a₂ x y R none) [DecidableEq X] :
    Valid A S L (b₀.link a₁ a₂ (b₀.hold a₂)) ∧
    Settles A S L (b₀.link a₁ a₂ (b₀.hold a₂)) a₁ a₂ x y R none :=
  ⟨g.link h x₀ y₀ p.2,joined_key,p.1.trans belongs⟩

theorem Answer.down (p : Answer A S L b₀ a₁ x y R ans) (r : U ⊆ R) :
    Answer A S L b₀ a₁ x y U ans := Correct.down p r

end Memo
end
end FastLDMI.Blocking.Route.Pipe
