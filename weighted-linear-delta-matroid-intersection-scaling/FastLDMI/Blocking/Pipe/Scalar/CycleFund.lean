import FastLDMI.Blocking.Pipe.Scalar.CycleRate

/-! The cycle potential covers fixed dispatch work, mandatory crossings and read costs. It drops by at least one group times the slab width at every nonempty iteration. -/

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

def energy (G : ℕ) (x : Pulse n) := meter G x + 2*weight x

theorem dissipates (b : Round A R χ G x₀ D x₁ x₂)
    (g : 0 < G) (d : x₀.ask.Nonempty) :
    energy G x₂ + G*n + n*(urgent x₁).card + motion x₀ x₂ ≤ energy G x₀ := by
  have r := b.progress g d
  have y := b.permanent
  have v := b.shift.vol univ
  have l := Nat.mul_le_mul_left n (card_le_card b.shift.stays)
  unfold energy
  unfold motion
  unfold weight at y ⊢
  omega

theorem debit {cost group u moves jobs E E' : ℕ}
    (l : cost*group ≤ 8100000*t*group + 800000*t*jobs + (u*moves)*group)
    (q : u*group*n ≤ 800*t)
    (e : E' + group*n + n*jobs + moves ≤ E) :
    cost*group*n + 8100000*t*E' ≤ 8100000*t*E := by
  have h := Nat.mul_le_mul_right n l
  have y := Nat.mul_le_mul_right moves q
  have b := Nat.mul_le_mul_left (8100000*t) e
  ring_nf at h y b ⊢
  omega

theorem cycle_funds (g : Available ω₀ t δ) (v : ScaleOK ω₀ t r)
    (a : Answers ω₀ χ) (e : Faithful A R χ x₀)
    (d : x₀.ask.Nonempty) (h : A.shallow r) :
    ((ω₀.cycle A x₀ x₀.ask.card).cost + 110*(n+1))*ω₀.table.group*n +
      8100000*(t*ω₀.steps)*energy ω₀.table.group (ω₀.cycle A x₀ x₀.ask.card).value ≤
      8100000*(t*ω₀.steps)*energy ω₀.table.group x₀ :=
  debit (cycle_rate g v e.bounded d h) v.unit
    (dissipates (cycle_ok g a e d) g.cost.grouped d)

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
