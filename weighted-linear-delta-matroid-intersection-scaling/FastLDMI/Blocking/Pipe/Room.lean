import FastLDMI.Blocking.Pipe.Stream

/-! Room for the full schedule follows from the input width before inspecting any actual charges. -/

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

theorem Receive.active (p : Receive A S L c step b j a) :
    a.active + carry a.reply (regions a.final.gate (j.names F)) + F.card ≤
    regions b.gate F + (j.names F).card + bonus a.reply 1 := by
  cases p with
  | skip =>
    change 0 + regions b.gate (j.names F) + _ ≤ _
    rw [zero_add]
    exact regions_expand
  | call e _ _ => exact active_charge e

theorem Receive.schedule (u : Receptive A S L c okay b)
    (p : Receive A S L c step b j a) :
    a.scheduled + carry a.reply (roomValue a.final c (L \ S)) ≤
      6 * a.active + roomValue b c (L \ S) := by
  cases p with
  | skip => exact le_rfl
  | call _ q _ => exact full_charge u.context.scheme q

theorem Space.transfer (h : Space c (L \ S) n₀ b F)
    (u : Receptive A S L c okay b)
    (w : Receive A S L c step b j a)
    (p : Accepted A S L c okay b j a)
    (e : a.reply = .loss W)
    (z : (j.names F).card ≤ n₀) : Space c (L \ S) n₀ a.final (j.names F) := by
  have t := w.active (F:=F)
  have v := w.schedule u
  rw [e,carry,bonus] at t
  rw [e,carry] at v
  have d := p.progress.space
  have b₀ := h.reserve
  refine ⟨z,?_⟩
  unfold roomFor at b₀ ⊢
  unfold roomValue at v
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
