import FastLDMI.Blocking.Pipe.Tier.NovelToken

/-! The worker's width balance on a losing comparison. -/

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
theorem same_idle
    (v : Compare A S L c (logged sink) φ ψ s₀ q p₀)
    (d : s₀.book.key q.a = s₀.book.key q.b) :
    p₀.next.demand Journal.meter = s₀.demand Journal.meter := by
  cases v with
  | skip l =>
    cases l with
    | same => rfl
    | right n | left n => exact (n d).elim
  | flat k | win k | cont k => exact (k.1 d).elim

theorem profit_loss
    (u : Ready A S L c ok s₀)
    (v : Admissible c S L F s₀ j) (l : F ⊆ s₀.book.used) (h : O ⊆ F)
    (y : Compare A S L c (logged sink) φ ψ (j.start s₀) (j.supply t₀) p₀)
    (t : Stage (j.start s₀) p₀.next n₀)
    (a : Limit c Journal.meter (j.start s₀) (j.names O) p₀ n₁)
    (e : p₀.reply = .loss W)
    (q : p₀.next.book.key j.a = p₀.next.book.key j.b) :
    Profit c O F Journal.meter s₀ j p₀.next (token c (j.start s₀) j.a j.b) := by
  unfold token
  split
  · next p => exact Profit.clean u v l h t a e p q
  next p =>
    by_cases k : (j.start s₀).book.key j.a = (j.start s₀).book.key j.b
    · apply Profit.trivial u ((v.activate u).2.1.chain t) l h q
      rw [same_idle y k,Tape.demand,Packet.static.1,Packet.static.2.1];rfl
    exact Profit.proxy u v l h t a e (fun w => p ⟨k,w⟩) q

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

