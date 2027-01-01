import FastLDMI.Blocking.Pipe.Charge

/-! Each newly exposed ordinary root and each unrepresented endpoint pays from its own name ticket. -/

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

theorem payment (h : Function.Injective c.ord)
    (a : Ready A S L c okay s₀)
    (d : Ready A S L c okay (s₁.transfer b₀ y₀))
    (v : Stage s₀ s₁ n₀) (w : Stage s₁ (s₁.transfer b₀ y₀) 0)
    (z : Stage (s₁.transfer b₀ y₀) s₂ n₁)
    (active : F ⊆ s₀.book.used) (cover : ∀ i ∈ U, c.ord i ∈ F)
    (separate : Disjoint (((c.deck s₁ e).free s₁.book U).image c.ord) E)
    (source : E ⊆ c.available s₀ F)
    (target : ans = none → Disjoint E (c.available s₂ F)) :
    ((c.deck s₁ e).free s₁.book U).card + E.card +
      c.reserve s₂ F (response s₂.book a₁ ans) ≤
      (c.available s₀ F).card + ((c.deck s₁ e).free b₀ U).card := by
  have l := visible_stage (e:=e) a v active cover
  cases ans with
  | none =>
    have r := visible_end (e:=e) d z (active.trans v.progress.sub) cover w.progress
    exact spent_union h l r separate source (target rfl)
      (((v.chain w).chain z).available a active)
  | some _ =>
    exact spent_union (G:=∅) h l (fun i _ u => (notMem_empty _ u).elim)
      separate source (disjoint_empty_right _) (empty_subset _)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
