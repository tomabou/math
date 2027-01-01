import FastLDMI.Blocking.Pipe.Inset

/-! Grouping of numerical column names during replay. Only the group index is needed on the forward pass. The masks are filled during the subsequent replay of confirmed records. -/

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

structure Memo (X I K : Type) where
  used : Finset X
  val : X → I → K
  key : X → X
  mask : X → Finset I

namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}
omit [Fintype I]


def hold (b : Memo X I K) (a : X) := b.mask (b.key a)

def Names (b : Memo X I K) (a : X) (x : I → K) :=
  a ∈ b.used ∧ b.val a = x

def Carries (b : Memo X I K) (a : X) (U : Finset I) :=
  a ∈ b.used ∧ U ⊆ b.hold a

structure Valid (A : I → I → K) (S L : Finset I) (b : Memo X I K) : Prop where
  backed : ∀ a ∈ b.used, b.key a ∈ b.used
  lit : ∀ a ∈ b.used, Signal L (b.val a)
  bound : ∀ a ∈ b.used, ∀ c ∈ b.used, b.key a = b.key c →
    Bound A S L (b.hold a) (b.val a) (b.val c)

theorem Valid.line (g : Valid A S L b₀) (e : Names b₀ a₁ x) : Signal L x :=
  e.2 ▸ g.lit _ e.1

theorem Valid.known (g : Valid A S L b₀) (u : Names b₀ a₁ x)
    (v : Names b₀ a₂ y) (l : b₀.key a₁ = b₀.key a₂) :
    Bound A S L (b₀.hold a₁) x y := by
  rw [←u.2,←v.2]
  exact g.bound _ u.1 _ v.1 l

theorem Valid.loop (g : Valid A S L b₀) (u : Names b₀ a₁ x) :
    Bound A S L (b₀.hold a₁) x x := g.known u u rfl

theorem Valid.bond (g : Valid A S L b₀) (u : Names b₀ a₁ x)
    (v : Names b₀ a₂ y) (l : b₀.key a₁ = b₀.key a₂) :
    Bond A S L (b₀.hold a₁) x y :=
  Bond.make (g.line u) (g.line v) (g.known u v l)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
