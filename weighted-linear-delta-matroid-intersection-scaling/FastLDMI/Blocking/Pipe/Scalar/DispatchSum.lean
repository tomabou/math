import FastLDMI.Blocking.Pipe.Scalar.DispatchTime

/-! Cost for one nonempty activation cycle, including the outer-loop test and continuation bookkeeping. -/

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

theorem cycle_time (y : Inquiry n N V W K) (a : Below x₀.pos)
    (d : x₀.ask.Nonempty) (h : A.shallow r) :
    (y.cycle A x₀ x₀.ask.card).cost + 110*(n+1) +
      exposure r (y.cycle A x₀ x₀.ask.card).value ≤
      9100*scale y.table.group n r +
      (y.fresh (forecast A x₀.live x₀.ask x₀.pos y.table.group x₀.ask.card).value).cost +
      (y.fresh (urgent (y.early A x₀ x₀.ask.card).value)).cost +
      exposure r x₀ := by
  have f := early_time y a d h
  have t := late_time (x₀:=(y.early A x₀ x₀.ask.card).value) y h
  have g := slab_le (G:=y.table.group) (n:=n) (r:=r)
  simp only [cycle]
  scalar_charges

structure ScaleOK (y : Inquiry n N V W K) (t r : ℕ) : Prop where
  large : 0 < n
  small : scale y.table.group n r ≤ 8*(t*y.steps)

theorem ScaleOK.unit (v : ScaleOK ω₀ t r) :
    unitPrice r*ω₀.table.group*n ≤ 800*(t*ω₀.steps) := by
  have z := v.small
  unfold unitPrice
  unfold scale at z
  ring_nf at z ⊢
  omega

theorem ScaleOK.width (v : ScaleOK ω₀ t r) :
    n+1 ≤ 8*(t*ω₀.steps) := slab_le.trans v.small

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
