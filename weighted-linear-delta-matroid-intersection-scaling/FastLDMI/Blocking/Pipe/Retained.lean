import FastLDMI.Blocking.Pipe.Balanced

/-! Accounting for successful interruptions and for full scheduling independently. -/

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
omit [Fintype I]

theorem Receiver.forecast_of (e : p₀.reply = .loss W) :
    (b.advance T j t₀ p₀).final.forecast = over T b.forecast t₀.visited ∧
    (b.advance T j t₀ p₀).final.gate = fuse b.gate j.a j.b := by
  unfold advance
  rw [e]
  exact ⟨rfl,rfl⟩

theorem Receiver.forecast_win (e : p₀.reply = .win plan) :
    (b.advance T j t₀ p₀).final.forecast = b.forecast := by
  unfold advance
  rw [e]

theorem active_charge (h : b.gate j.a ≠ b.gate j.b) :
    1 + carry p₀.reply (regions (b.advance T j t₀ p₀).final.gate (j.names F))
      + F.card ≤ regions b.gate F + (j.names F).card + bonus p₀.reply 1 := by
  have y := regions_expand (j:=j) (z₀:=b.gate) (F:=F)
  cases e : p₀.reply with
  | loss W =>
    rw [(Receiver.forecast_of e).2,carry,bonus]
    have v := regions_fuse (F:=F) h
    omega
  | win =>
    rw [carry,bonus]
    omega

theorem full_charge (g : Scheme T c.H b.forecast A)
    (q : Lane.Ask c.row T c.H b.forecast A j.x j.y t₀
      (cluster T b.forecast t₀.visited)) :
    units t₀ + carry p₀.reply (roomValue (b.advance T j t₀ p₀).final c T) ≤
      6 + roomValue b c T := by
  have y := q.charge g
  unfold Lane.Tree.extra at y
  unfold roomValue units
  cases e : p₀.reply with
  | loss W =>
    rw [carry,(Receiver.forecast_of e).1,over]
    omega
  | win =>
    rw [carry]
    omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
