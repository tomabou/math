import FastLDMI.Blocking.Pipe.Scalar.Permanent

/-! A logarithmic term accounts for successive halvings in one slab invocation. The linear potential is retained across price periods. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

namespace Activation
variable {U F S D T R J H : Finset (Fin n)} {u v y z : Fin n}
  {p q f w b h e : CursorMap n} {links : Fin n → Option (Fin n)}

variable {r₀ r₁ : Refund n}

variable [LinearOrder I] [Fintype I] {A : Readout n I K} {a₀ a₁ : Find n}

variable {x₀ x₁ x₂ : Pulse n} {χ θ δ₀ : CursorMap n} {L : Finset (Fin n)}

def meter (G : ℕ) (x : Pulse n) := weight x + G*n*Nat.log 2 (x.ask.card+1)

theorem Round.half (b : Round A R χ G x₀ D x₁ x₂) (v : 2*x₁.ask.card < x₀.ask.card) :
    Nat.log 2 (x₂.ask.card+1) + 1 ≤ Nat.log 2 (x₀.ask.card+1) := by
  have y := card_le_card b.second.shift.ask
  rw [← Nat.log_mul_base (b:=2) (by decide) (Nat.succ_ne_zero _)]
  exact Nat.log_mono_right (by omega)

theorem Round.progress (b : Round A R χ G x₀ D x₁ x₂)
    (g : 0 < G) (d : x₀.ask.Nonempty) : meter G x₂ + G*n ≤ meter G x₀ := by
  have h := b.rebate
  have l : Nat.log 2 (x₂.ask.card+1) ≤ Nat.log 2 (x₀.ask.card+1) :=
    Nat.log_mono_right (Nat.add_le_add_right (card_le_card b.shift.ask) _)
  unfold meter
  rcases b.first.progress b.batch g d with t|t
  · have y := Nat.mul_le_mul_left (G*n) (b.half t)
    rw [Nat.mul_succ] at y
    omega
  have y := Nat.mul_le_mul_left (G*n) l
  omega

theorem Round.permanent (b : Round A R χ G x₀ D x₁ x₂) :
    weight x₂ + n*(urgent x₁).card ≤ weight x₀ := by
  have h := b.rebate
  rw [mul_add] at h
  omega

theorem Shift.weight (s : Shift A R χ x₀ x₁) :
    Activation.weight x₁ ≤ Activation.weight x₀ :=
  Nat.add_le_add (s.vol univ) (Nat.mul_le_mul_left _ (card_le_card s.stays))

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
