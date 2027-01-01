import FastLDMI.Blocking.Pipe.Reservation

/-! All additive charges telescope at the first genuine win. -/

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
omit [Fintype I]

def Receiver.idle (b : Receiver X I K Y) : Arrival X I K Y := ⟨b,.loss ∅,∅,0,0,0,0⟩

def Arrival.cont (a d : Arrival X I K Y) : Arrival X I K Y :=
  ⟨d.final,d.reply,a.paid ∪ d.paid,a.active + d.active,a.retained + d.retained,
    a.visits + d.visits,a.scheduled + d.scheduled⟩

theorem Charge.idle (r : Traced c T F courier b) :
    Charge c T m courier b F F b.idle := by
  constructor
  · exact r
  · exact le_rfl
  · change 0 + c.fuel b.tape F + 2 * F.card ≤ _ + _ + 0 + 0
    simp
  · exact le_rfl
  · change 0 + regions b.gate F + _ ≤ _ + _ + 0
    rw [zero_add,Nat.add_zero]
  · change 0 + held b c T F ≤ 6 * 0 + _ + 0
    simp
  exact le_rfl

theorem Charge.chain (r : Charge c T m courier b F G a)
    (w : a.reply = .loss W)
    (p : Charge c T m courier a.final G E a') :
    Charge c T m courier b F E (a.cont a') := by
  obtain ⟨_,l₁,f₁,c₁,a₁,d₁,s₁⟩ := r
  obtain ⟨h,l₂,f₂,c₂,a₂,d₂,s₂⟩ := p
  rw [w,bonus,Machine.reserve] at l₁
  rw [w,bonus,Machine.after] at f₁
  rw [w,carry,bonus] at a₁ d₁
  rw [w,carry] at s₁
  rw [Machine.credit] at l₂
  rw [Machine.credit] at l₁
  constructor
  · exact h
  · simp only [Machine.credit,Arrival.cont]
    omega
  · simp only [Arrival.cont]
    omega
  · simp only [Arrival.cont]
    omega
  · simp only [Arrival.cont]
    omega
  · simp only [Arrival.cont]
    omega
  simp only [Arrival.cont]
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
