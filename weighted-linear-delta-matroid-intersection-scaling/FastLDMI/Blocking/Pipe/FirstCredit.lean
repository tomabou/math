import FastLDMI.Blocking.Pipe.Auction

/-! The first daughter has either two ordered ordinary labels or an untouched temporary label. -/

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

theorem Funded.initial (h : Function.Injective c.ord)
    (u : Ready A S L c okay s₀) (n : 0 < s₀.spare.length)
    (ctx : Context A S L c φ ψ) (a : Admitted A S L c φ s₀ j₀)
    (p : Clean c s₀ j₀.name (j₀.peer c)) (r : Funded c φ s₀ j₀ F R)
    (t : Rich c φ (j₀.load A s₀ k) (j₀.account A s₀ k F) R)
    (d : k ∈ R) (y : k ∈ c.H) (w : V ⊆ R) :
    Funded c φ (j₀.load A s₀ k) (initialJob A S L c φ ψ s₀ j₀ k t₁)
      (j₀.account A s₀ k F) V := by
  have z := (t.cover _ d y).2
  have peer := r.peer (A:=A) (k:=k) p
  have low := a.lane.early.1
  have g := (ctx.scheme.root (ctx.scheme.later y)).1
  refine ⟨t.sub w,?_,?_,?_⟩
  all_goals
    simp only [initialJob,Job.first,Owned,Job.peer,Lane.first,Lane.pair]
    by_cases b : A j₀.lane.j k = 0
    · simp only [b,if_true]
      split
      · first | exact z | exact peer | exact fun i _ e => (h e).symm ▸ g
      first | exact peer | exact z | exact fun i _ e => (h e).symm ▸ low
    simp only [if_neg b]
    first
    | rw [Job.account,if_neg b];exact loan_mem
    | exact z
    | exact fun i w e => (u.outside (u.head n) _ w e).elim

end Memo
end
end FastLDMI.Blocking.Route.Pipe
