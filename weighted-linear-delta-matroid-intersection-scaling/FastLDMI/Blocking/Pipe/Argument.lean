import FastLDMI.Blocking.Pipe.RootPending

/-! At the root of a suffix comparison the two incoming numerical names have no pre-existing ordinary debts. -/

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

structure Argument (I X K : Type) where
  x : I → K
  y : I → K
  a : X
  b : X
  tree : Lane.Tree I

variable {q : Argument I X K}

def Argument.pivots (q : Argument I X K) (T : Finset I) (φ : I → I) :=
  cluster T φ q.tree.visited

structure Supplied (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (φ : I → I) (s : Tape X I K Y) (q : Argument I X K) : Prop where
  x : Names s.book q.a q.x
  y : Names s.book q.b q.y
  route : Lane.Ask c.row (L \ S) c.H φ A q.x q.y q.tree (q.pivots (L \ S) φ)

def Delivered (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (okay : Y → Prop) (φ : I → I) (s : Tape X I K Y) (q : Argument I X K)
    (p : Notice X I K Y) :=
  Report A S L c okay s q.a q.b q.x q.y (q.pivots (L \ S) φ) (units q.tree) p

def Argument.seal (q : Argument I X K) (S L : Finset I)
    (ψ : I → I) (p : Notice X I K Y) :=
  (p.seal (L \ S) ψ q.a q.b ∅ ∅).retire q.tree.visited

theorem Supplied.seal (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (v : Supplied A S L c φ s₀ q)
    (p : Verified A S L c okay s₀ q.x q.y c₀ p₀)
    (h : c₀ ≤ units q.tree) :
    Delivered A S L c okay φ s₀ q (q.seal S L ψ p₀) :=
  ((p.inc h).confirm v.x v.y
    (v.route.receipt u.guide ctx.scheme ctx.truth ctx.shadow p.correct)).retire
    (clustered ((v.route.here ctx.scheme).trans ctx.scheme.later)) (pending_root ctx v.route)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
