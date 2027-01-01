import FastLDMI.Blocking.Pipe.Scalar.CutParts

/-! A round either halves the unresolved population or pays for a batch of width-scaled work using actual cursor motion and permanent removals. -/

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

theorem Checked.payment (b : Checked A R χ D x₀ x₁)
    (a : Batch A x₀.live x₀.ask x₀.pos G D) :
    stake G n*x₁.ask.card ≤
      x₀.ask.card*(motion x₀ x₁ + n + n*((lost x₀ x₁).card + (urgent x₁).card)) := by
  obtain ⟨s,t,q⟩ := b.parts a
  have v := a.pressure _ _ (b.barrier a)
  rw [s,mul_add,reserve,t,q] at v
  have w := Nat.mul_le_mul_left x₀.ask.card (b.shift.motion (cut x₀ x₁))
  rw [mul_add] at w
  rw [mul_add,mul_add,←mul_assoc x₀.ask.card n,mul_add]
  omega

theorem pressure_bound (g : 0 < G) (z : 0 < m)
    (y : stake G n*k ≤ m*(i+n+n*j)) (a : m ≤ 2*k) :
    G*n ≤ i+n*j := by
  have v : m*(4*(G*n)) ≤ stake G n*k := by
    refine le_trans (Nat.mul_le_mul_right _ a) (le_of_eq ?_)
    unfold stake;ring
  have b := (Nat.mul_le_mul_left_iff z).mp (v.trans y)
  have c := Nat.le_mul_of_pos_left n g
  omega

theorem Checked.progress (b : Checked A R χ D x₀ x₁)
    (a : Batch A x₀.live x₀.ask x₀.pos G D) (g : 0 < G) (t : x₀.ask.Nonempty) :
    2*x₁.ask.card < x₀.ask.card ∨
      G*n ≤ motion x₀ x₁ + n*((lost x₀ x₁).card+(urgent x₁).card) := by
  exact lt_or_ge (2*x₁.ask.card) x₀.ask.card |>.imp_right
    (pressure_bound g (card_pos.mpr t) (b.payment a))

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
