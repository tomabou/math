import FastLDMI.Blocking.Pipe.CallCost

/-! The two subordinate traversals share one credit account. -/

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

theorem Limit.out {r : Option (Plan I K)} (l : Limit c m s₀ F (.out s₁ a₁ ans R tr) n₀)
    (p : r.isSome = ans.isSome) :
    Limit c m s₀ F (.out s₁ a₂ r R tr) n₀ := by
  refine l.relabel rfl ?_ rfl
  cases ans <;> cases r <;> first | rfl | contradiction

theorem Limit.idle : Limit c m s₀ F (.out s₀ a₁ none R .leaf) n₀ := by
  constructor
  · exact le_rfl
  change 0 + c.fuel s₀ F ≤ c.fuel s₀ F + n₀ + 0
  omega

theorem Limit.chain (l : Limit c m s₀ F p₀ n₀)
    (e : p₀.reply = .loss W) (r : Limit c m p₀.next F p₁ n₁)
    (a : p₂.next = p₁.next) (b : wins p₂.reply = wins p₁.reply)
    (d : p₂.visits = p₀.visits + p₁.visits) : Limit c m s₀ F p₂ (n₀ + n₁) := by
  obtain ⟨x,y⟩ := l
  rw [e] at x y
  change c.credit m p₀.next F ≤ c.credit m s₀ F at x
  change p₀.visits + c.fuel p₀.next F ≤ c.fuel s₀ F + n₀ at y
  have t : Limit c m p₀.next F {p₂ with visits := p₁.visits} n₁ :=
    r.relabel a b rfl
  constructor
  · exact t.demand.trans (Nat.add_le_add x le_rfl)
  have v : p₁.visits + c.after p₂.next F p₂.reply ≤
      c.fuel p₀.next F + n₁ + bonus p₂.reply F.card := t.visits
  omega

theorem Limit.won (l : Limit c m s₀ F p₀ n₀) (e : p₀.reply = .win plan) :
    Limit c m s₀ F (wonNotice A S L ψ i p₀ plan) n₀ :=
  l.relabel rfl (by rw [e];rfl) rfl

end Memo
end
end FastLDMI.Blocking.Route.Pipe
