import FastLDMI.Blocking.Pipe.CompareCost

/-! A child service records every declared label and increments a work counter when it receives a request. -/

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

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}
variable {q : Argument I X K}

variable {F G E B₀ : Finset X} {m : Y → ℕ} {n₀ n₁ : ℕ}
omit [Fintype I]

structure Courier (step : Deck.Child X Y I K) where
  seen : Y → X → (I → K) → Prop
  calls : Y → ℕ
  add : ∀ {s t a x y u p R}, step s t a x y u p R →
    ∀ {b z}, seen u b z → seen s b z ∨ (b = a ∧ z = y) ∨ (t = some b ∧ z = x)
  inc : ∀ {s t a x y u p R}, step s t a x y u p R → calls u ≤ calls s + 1

def Eligible (ord : I → X) (base : I → I) (T : Finset I) (F : Finset X) (a : X) :=
  ∀ i ∈ T, ord i = a → ord (base i) ∈ F

def Exportable (ord : I → X) (T : Finset I) (F : Finset X) (a : X) :=
  ∀ i ∈ T, ord i = a → a ∈ F

def Catalog (ord : I → X) (base : I → I) (T : Finset I) (F : Finset X)
    (b : Memo X I K) :=
  ∀ a ∈ b.used, Eligible ord base T F a →
    ∀ v ∈ b.used, b.key v = b.key a → Eligible ord base T F v

def Sent (ord : I → X) (T : Finset I) (F Z : Finset X) (b : Memo X I K)
    (a : X) (x : I → K) :=
  a ∈ Z ∧ b.val a = x ∧ Exportable ord T F a

structure Ledger (ord : I → X) (base : I → I) (T : Finset I)
    (F Z : Finset X) (b : Memo X I K) (r : Courier step) (s : Y) : Prop where
  catalog : Catalog ord base T F b
  sent : ∀ a x, r.seen s a x → Sent ord T F Z b a x

structure Reportable (c : Machine I X) (T : Finset I) (F : Finset X)
    (s : Tape X I K Y) (r : Courier step) : Prop extends
    Ledger c.ord c.base T F s.listed s.book r s.child where
  ords : ∀ i ∈ T, c.ord i ∈ s.listed → i ∉ c.H

structure Access (c : Machine I X) (T : Finset I) (F : Finset X) : Prop where
  order : StrictAnti c.ord
  roots : ∀ i ∈ T, c.ord i ∈ F → c.base i = i

end Memo
end
end FastLDMI.Blocking.Route.Pipe
