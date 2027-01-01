import FastLDMI.Blocking.Pipe.Scalar.InquiryCorrect

/-! Embedded cursor sums coincide with their local values. Survey setup and slicing fit into a single empty sweep across the row blocks. -/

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

open Pointer
variable {N : ℕ}

namespace Inquiry

variable {ω₀ : Inquiry n N V W K}

theorem lifted_sum (y : Inquiry n N V W K) (p : CursorMap N) (F : Finset (Fin n)) :
    credits (F.image y.slot) p = volume F (fun i => p (y.slot i)) := by
  unfold credits volume
  exact sum_image y.injective.injOn

theorem lift_credit (y : Inquiry n N V W K) (p : CursorMap n) (F : Finset (Fin n)) :
    credits (F.image y.slot) (y.padded p) = volume F p := by
  rw [lifted_sum]
  simp only [pad_slot]

theorem send_credit (y : Inquiry n N V W K) (p : CursorMap n) (F : Finset (Fin n)) :
    credits (F.image y.slot)
      (y.table.run (F.image y.slot) (y.padded p) y.steps).value =
      volume F (y.send F p).value := by
  rw [lifted_sum]
  exact sum_congr rfl (fun i _ => (send_eq y F p i).symm)

theorem Available.work (g : Available ω₀ t δ) : N+1 ≤ 2*(t*ω₀.steps) := by
  have y := (Nat.le_mul_of_pos_right ω₀.table.width g.cost.grouped).trans g.cost.rule.area
  have e := g.enough.trans (Nat.mul_le_mul_right _ y)
  have s := Nat.mul_pos g.cost.rule.work g.steps
  omega

theorem Available.charge (g : Available ω₀ t δ) (l : i ≤ j+100*(N+1)) :
    i*ω₀.table.group ≤ j*ω₀.table.group + 200*t*(ω₀.steps*ω₀.table.group) := by
  have b := Nat.mul_le_mul_left 100 g.work
  rw [show 200*t*(ω₀.steps*ω₀.table.group) = 200*(t*ω₀.steps)*ω₀.table.group by ring,
      ←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
