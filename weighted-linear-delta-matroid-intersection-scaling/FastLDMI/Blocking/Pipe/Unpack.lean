import FastLDMI.Blocking.Pipe.Argument

/-! Unpacking the first fork of a root tree. -/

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
omit [Fintype I]

def Argument.firstSet (q : Argument I X K) (T : Finset I) (φ : I → I)
    (k : I) (t : Lane.Tree I) :=
  (Lane.start T φ q.x q.y k).Seats ∪ cluster T φ t.visited

structure Division (A : I → I → K) (T : Finset I) (c : Machine I X)
    (φ : I → I) (q : Argument I X K) (k : I) (t₁ t₂ : Lane.Tree I) : Prop where
  split : Split c.H q.x q.y k
  left : Lane.Search c.row T c.H φ A (Lane.start T φ q.x q.y k) t₁
    (q.firstSet T φ k t₁)
  right : ∃ W, Lane.Search c.row T c.H φ A
    (Lane.follow (q.firstSet T φ k t₁) q.x q.y k) t₂ W

theorem Supplied.division (w : Supplied A S L c φ s₀ q)
    (e : q.tree = .fork k t₁ t₂) : Division A (L \ S) c φ q k t₁ t₂ := by
  have z := w.route
  generalize q.pivots (L \ S) φ = U at z
  rw [e] at z
  cases z with
  | fork g l r =>
    have h := l.report
    rw [h] at l r
    exact ⟨test_some g,l,_,r⟩

theorem Supplied.flat (w : Supplied A S L c φ s₀ q) (e : q.tree = .leaf) :
    Flat c.H q.x q.y := by
  have z := w.route
  generalize q.pivots (L \ S) φ = U at z
  rw [e] at z
  cases z with
  | done v => exact test_none v

theorem Division.contact (g : Scheme (L \ S) c.H φ A)
    (w : Division A (L \ S) c φ q k t₁ t₂) :
    k ∈ q.firstSet (L \ S) φ k t₁ :=
  w.left.origin g w.split.last.1

theorem Argument.units (v : q.tree = .fork k t₁ t₂) :
    Memo.units q.tree = Memo.units t₁ + Memo.units t₂ + 2 := by
  rw [v]
  simp only [Memo.units,Lane.Tree.splits]
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
