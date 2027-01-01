import FastLDMI.Blocking.Pipe.Children

/-! The two recursive pieces of a recorded fork are forced by its pivot and child subtrees. -/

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
omit [Fintype I]

def firstSet (A : I → I → K) (T : Finset I) (φ : I → I) (l : Lane I K)
    (k : I) (t : Lane.Tree I) :=
  (Lane.first T φ A l k).Seats ∪ cluster T φ t.visited

structure Parts (A : I → I → K) (T : Finset I) (c : Machine I X)
    (φ : I → I) (l : Lane I K) (k : I) (t₁ t₂ : Lane.Tree I) : Prop where
  split : Lane.Splice l A c.H k
  left : Lane.Search c.row T c.H φ A (Lane.first T φ A l k) t₁ (firstSet A T φ l k t₁)
  right : ∃ W, Lane.Search c.row T c.H φ A
    (Lane.second A l k (firstSet A T φ l k t₁)) t₂ W

theorem Admitted.parts (j : Admitted A S L c φ s₀ j₀)
    (e : j₀.tree = .fork k t₁ t₂) :
    Parts A (L \ S) c φ j₀.lane k t₁ t₂ := by
  have z := j.route
  generalize j₀.result (L \ S) φ = U at z
  rw [e] at z
  cases z with
  | fork g l r =>
    have h := l.report
    rw [h] at l r
    exact ⟨test_some g,l,_,r⟩

theorem Admitted.flat (j : Admitted A S L c φ s₀ j₀) (e : j₀.tree = .leaf) :
    Flat c.H j₀.lane.screen (A j₀.lane.j) := by
  have z := j.route
  generalize j₀.result (L \ S) φ = U at z
  rw [e] at z
  cases z with
  | done v => exact test_none v

theorem Parts.contact (g : Scheme (L \ S) c.H φ A)
    (v : Parts A (L \ S) c φ j₀.lane k t₁ t₂) :
    k ∈ firstSet A (L \ S) φ j₀.lane k t₁ :=
  v.left.includes (Lane.first_lower (self_fiber (g.later v.split.last.1)))

end Memo
end
end FastLDMI.Blocking.Route.Pipe
