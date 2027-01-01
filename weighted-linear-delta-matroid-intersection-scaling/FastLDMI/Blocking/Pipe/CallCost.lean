import FastLDMI.Blocking.Pipe.SubmitCost

/-! Compositional rules for reply accounting. Only the last subcall may succeed. -/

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

def wins (r : Reply I K) : Bool :=
  match r with
  | .win _ => true
  | .loss _ => false

theorem Limit.weaken (l : Limit c m s₀ F p₀ n₀) (z : n₀ ≤ n₁) :
    Limit c m s₀ F p₀ n₁ :=
  ⟨l.demand,l.visits.trans (Nat.add_le_add (Nat.add_le_add le_rfl z) le_rfl)⟩

theorem Limit.change (l : Limit c m s₀ F p₀ n₀)
    (u : p₁.next.demand m = p₀.next.demand m)
    (a : (c.available p₁.next F).card ≤ (c.available p₀.next F).card)
    (f : c.fuel p₁.next F ≤ c.fuel p₀.next F)
    (r : wins p₁.reply = wins p₀.reply) (p : p₁.visits = p₀.visits) :
    Limit c m s₀ F p₁ n₀ := by
  obtain ⟨x,y⟩ := l
  cases b : p₀.reply <;> cases d : p₁.reply <;> rw [b,d] at r <;> try contradiction
  · rw [b] at x y
    constructor
    · rw [d,u]
      exact (Nat.add_le_add le_rfl a).trans x
    rw [d,p]
    exact (Nat.add_le_add le_rfl f).trans y
  rw [b] at x y
  constructor
  · rw [d,u]
    exact x
  rw [d,p]
  exact y

theorem Limit.relabel (l : Limit c m s₀ F p₀ n₀)
    (u : p₁.next = p₀.next) (r : wins p₁.reply = wins p₀.reply)
    (p : p₁.visits = p₀.visits) : Limit c m s₀ F p₁ n₀ :=
  l.change (by rw [u]) (by rw [u]) (by rw [u]) r p

theorem Limit.post (l : Limit c m s₀ F p₀ n₀)
    (v : Ready A S L c okay p₀.next) (z : Stage p₀.next p₁.next c₀)
    (a : F ⊆ p₀.next.book.used) (u : p₁.next.demand m = p₀.next.demand m)
    (r : wins p₁.reply = wins p₀.reply) (p : p₁.visits = p₀.visits) :
    Limit c m s₀ F p₁ n₀ :=
  l.change u (card_le_card (z.available v a)) (z.fuel v a) r p

end Memo
end
end FastLDMI.Blocking.Route.Pipe
