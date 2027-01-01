import FastLDMI.Blocking.Pipe.TransitFlat

/-! Entitlements maintained during the two daughters of a split. -/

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

variable {courier : Courier step} {base : I → I} {δ : Deck I X}

structure ActiveJob (c : Machine I X) (T : Finset I) (φ : I → I)
    (s : Tape X I K Y) (j : Job I X K) (F : Finset X) (R : Finset I) :
    Prop extends Rich c φ s F R where
  left : Eligible c.ord c.base T F j.name
  right : j.peer c ∈ F

theorem ActiveJob.sub (u : ActiveJob c T φ s₀ j₀ F R) (v : V ⊆ R) :
    ActiveJob c T φ s₀ j₀ F V := ⟨u.toRich.sub v,u.left,u.right⟩

theorem ActiveJob.before (r : ActiveJob c T φ s₀ j₀ F (j₀.seal S L c ψ p₀).paid) :
    ActiveJob c T φ s₀ j₀ F p₀.paid := r.sub (Notice.exposed (p₀:=p₀))

theorem ActiveJob.initial (h : Access c (L \ S) F)
    (u : Ready A S L c okay s₀) (n : 0 < s₀.spare.length)
    (r : ActiveJob c (L \ S) φ s₀ j₀ F R) (t : Stage s₀ (j₀.load A s₀ k) 1)
    (d : k ∈ R) (y : k ∈ c.H) (w : V ⊆ R) :
    ActiveJob c (L \ S) φ (j₀.load A s₀ k) (initialJob A S L c φ ψ s₀ j₀ k t₁) F V := by
  have z := (r.cover _ d y).2
  have p := r.right
  refine ⟨(r.toRich.stage t).sub w,?_,?_⟩
  all_goals
    simp only [initialJob,Job.first,Job.peer,Lane.first,Lane.pair]
    by_cases b : A j₀.lane.j k = 0
    · simp only [b,if_true]
      split <;> first | exact z | exact p | exact h.includes z | exact h.includes p
    simp only [if_neg b]
    first | exact Eligible.fresh u (u.head n) | exact z

theorem ActiveJob.second (h : Access c (L \ S) F)
    (ctx : Context A S L c φ ψ) (a : Admitted A S L c φ s₀ j₀)
    (r : ActiveJob c (L \ S) φ s₀ j₀ F R)
    (z : Parts A (L \ S) c φ j₀.lane k t₁ t₂) (t : Stage s₀ s₁ n₀)
    (d : k ∈ R) (v : t₁.visited ⊆ R) (w : V ⊆ R) :
    ActiveJob c (L \ S) φ s₁ (laterJob A S L c φ j₀ k t₁ t₂ W) F V := by
  have m := z.marked ctx a r.toRich d r.right v
  have pin := m _ (pin_minimal (z.contact ctx.scheme))
  refine ⟨(r.toRich.stage t).sub w,?_,?_⟩
  all_goals
    simp only [laterJob,Job.second,Job.peer,Lane.second]
    split <;> first | exact r.left | exact h.includes r.right | exact pin

end Memo
end
end FastLDMI.Blocking.Route.Pipe
