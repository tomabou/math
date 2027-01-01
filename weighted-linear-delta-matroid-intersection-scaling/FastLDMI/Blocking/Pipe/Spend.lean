import FastLDMI.Blocking.Pipe.Supply

/-! On returning to the root the second daughter receives exactly the unused part of the same account. -/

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

theorem SuppliedNames.second (ctx : Context A S L c φ ψ)
    (p : Clean c s₀ q.a q.b) (r : SuppliedNames c φ s₀ q F R)
    (z : Division A (L \ S) c φ q k t₁ t₂)
    (t : Rich c φ s₁ (loan F (q.lender k) e) R)
    (d : k ∈ R) (v : t₁.visited ⊆ R) (w : V ⊆ R) :
    Funded c φ s₁ (q.second (L \ S) φ k t₁ t₂ W) (loan F (q.lender k) e) V := by
  have h := z.split.last.1
  have m := (z.left.bounds ctx.scheme (Lane.Valid.start ctx.scheme h)).1
  have a : Marked c (loan F (q.lender k) e) (q.firstSet (L \ S) φ k t₁) := by
    rw [Argument.firstSet,Lane.start_seats]
    exact (Marked.of_fiber ctx.scheme h (t.cover _ d h).2).union (t.cluster ctx.scheme v m)
  have j := a _ (pin_minimal (z.contact ctx.scheme))
  refine ⟨t.sub w,?_,?_,?_⟩
  · simp only [Argument.second,Argument.lender]
    split
    · exact lend r.x p.distinct
    exact lend r.y p.distinct.symm
  · exact j
  intro i b f
  simp only [Argument.second] at f
  split at f
  · exact (r.a _ b f).elim
  exact (r.b _ b f).elim

omit [Fintype I] in
theorem Limit.both (l : Limit c m s₀ F p₀ n₀)
    (e : p₀.reply = .loss W) (r : Limit c m p₀.next F p₁ n₁) :
    Limit c m s₀ F (q.cont L k W p₀ p₁) (n₀ + n₁) := by
  refine l.chain e r rfl ?_ rfl
  simp only [Argument.cont]
  cases p₁.reply <;> rfl

end Memo
end
end FastLDMI.Blocking.Route.Pipe
