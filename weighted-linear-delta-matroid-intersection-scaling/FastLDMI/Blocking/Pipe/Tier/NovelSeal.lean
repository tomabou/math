import FastLDMI.Blocking.Pipe.Tier.NovelFlat

/-! Sheet seals preserve the child ledger and can only remove available names. -/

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

variable {j : Packet I X K} {z₀ z₁ z₂ : X → X}

variable {b : Receiver X I K Y} {a a' : Arrival X I K Y}

variable {qs rs : List (Packet I X K)} {b₁ b₂ : Receiver X I K Y}
    {a₀ a₁ a₂ : Arrival X I K Y}

variable {ys zs : List (Arrival X I K Y)}

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}
    {letter : Mail X I K}

variable {sink : Sink X Y I K} {s t t' : Journal X Y I K}

variable {p : Ports X} {budget : ℕ} {a₁ a₂ : X}


namespace Novel
variable {O P₀ Z₀ : Finset X} {w₀ w₁ : ℕ}

variable {r : Reader I X}

variable {b₀ b₁ b₂ : Memo X I K}
    {s₀ s₁ s₂ s₃ : Tape X I K (Journal X Y I K)}
    {ok : Journal X Y I K → Prop}
    {p₀ p₁ p₂ : Notice X I K (Journal X Y I K)}
    {b : Receiver X I K (Journal X Y I K)}
    {a a' : Arrival X I K (Journal X Y I K)}
    {ys zs : List (Arrival X I K (Journal X Y I K))}


theorem confirm_stage : Stage p₀.next (p₀.confirm a₁ a₂ q₀).next 0 := by
  cases q₀
  · exact Stage.attach
  exact Stage.refl

theorem confirm_price : expense r (p₀.confirm a₁ a₂ q₀).next = expense r p₀.next := by
  cases q₀ <;> rfl

theorem argument_stage :
    Stage p₀.next (q.seal S L ψ p₀).next 0 := by
  rw [Argument.seal,Notice.next_retire]
  exact confirm_stage

theorem argument_price : expense r (q.seal S L ψ p₀).next = expense r p₀.next := by
  rw [Argument.seal,Notice.next_retire]
  exact confirm_price

theorem visit_stage :
    Stage p₀.next (j₀.seal S L c ψ p₀).next 0 := by
  rw [Job.seal,Notice.next_retire]
  exact confirm_stage

theorem visit_price : expense r (j₀.seal S L c ψ p₀).next = expense r p₀.next := by
  rw [Job.seal,Notice.next_retire]
  exact confirm_price

theorem connect_stage :
    Stage p₂.next (q.seal S L ψ ((q.cont L k W p₁ p₂).connect e a₁)).next 0 :=
  (confirm_stage (p₀:=q.cont L k W p₁ p₂) (q₀:=(q.cont L k W p₁ p₂).reply)
    (a₁:=e) (a₂:=a₁)).chain argument_stage

theorem connect_price :
    expense r (q.seal S L ψ ((q.cont L k W p₁ p₂).connect e a₁)).next =
      expense r p₂.next := by
  rw [argument_price,Notice.connect,confirm_price];rfl

theorem connect_loss
    (d : (q.seal S L ψ ((q.cont L k W p₁ p₂).connect e a₁)).reply = .loss V) :
    ∃ Z, p₂.reply = .loss Z := by
  cases h : p₂.reply with
  | loss W => exact ⟨W,rfl⟩
  | win => rw [Argument.seal,Notice.reply_retire,Notice.seal,Notice.connect,Argument.cont,h] at d; contradiction

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

