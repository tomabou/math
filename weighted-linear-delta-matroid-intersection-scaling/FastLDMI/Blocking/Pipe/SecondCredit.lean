import FastLDMI.Blocking.Pipe.FirstCredit

/-! Only the left failure can supply the minimum representative for the second daughter. -/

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

theorem Parts.marked (ctx : Context A S L c φ ψ)
    (a : Admitted A S L c φ s₀ j₀)
    (p : Parts A (L \ S) c φ j₀.lane k t₁ t₂)
    (t : Rich c φ s₁ G R) (d : k ∈ R) (r : j₀.peer c ∈ G)
    (v : t₁.visited ⊆ R) :
    Marked c G (firstSet A (L \ S) φ j₀.lane k t₁) := by
  have z := p.split.last.1
  have w := (p.left.bounds ctx.scheme (a.lane.open ctx.scheme p.split)).1
  rw [firstSet,Lane.first_seats]
  refine ((Marked.of_fiber ctx.scheme z (t.cover _ d z).2).union ?_).union
    (t.cluster ctx.scheme v w)
  split
  · exact .of_min a.lane.early r
  exact .empty

theorem Funded.second (h : Function.Injective c.ord)
    (ctx : Context A S L c φ ψ) (a : Admitted A S L c φ s₀ j₀)
    (p : Clean c s₀ j₀.name (j₀.peer c)) (r : Funded c φ s₀ j₀ F R)
    (z : Parts A (L \ S) c φ j₀.lane k t₁ t₂)
    (t : Rich c φ s₁ (j₀.account A s₀ k F) R)
    (d : k ∈ R) (v : t₁.visited ⊆ R) (w : V ⊆ R) :
    Funded c φ s₁ (laterJob A S L c φ j₀ k t₁ t₂ W) (j₀.account A s₀ k F) V := by
  have m := z.marked ctx a t d (r.peer p) v
  have pin := m _ (pin_minimal (z.contact ctx.scheme))
  have l := r.left
  have g := r.peer (A:=A) (k:=k) p
  have y := a.lane.early.1
  refine ⟨t.sub w,?_,?_,?_⟩
  all_goals
    simp only [laterJob,Job.second,Job.peer,Owned,Lane.second]
    by_cases b : A j₀.lane.j k = 0
    · simp only [b,if_true]
      first
      | rw [Job.account,if_pos b];exact l
      | exact pin
      | exact r.owned
    simp only [if_neg b]
    first | exact g | exact pin | exact fun i _ e => (h e).symm ▸ y

end Memo
end
end FastLDMI.Blocking.Route.Pipe
