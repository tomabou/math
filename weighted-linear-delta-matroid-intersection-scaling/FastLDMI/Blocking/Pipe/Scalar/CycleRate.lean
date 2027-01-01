import FastLDMI.Blocking.Pipe.Scalar.DispatchSum

/-! The two surveys use the common rectangular multiplication rate. The only variable terms are the mandatory crossings and the cursor decreases of the actual execution. -/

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

theorem combined {fees b₀ b₁ steps group jobs : ℕ}
    (a : fees ≤ 9100*scale group n r + b₀ + b₁ + c)
    (l : scale group n r ≤ 8*(t*steps))
    (h : b₀*group ≤ 800000*t*steps*(i+group))
    (d : b₁*group ≤ 800000*t*steps*(jobs+group)) (q : i ≤ 8*group) :
    fees*group ≤ 8100000*(t*steps)*group + 800000*(t*steps)*jobs + c*group := by
  have b := Nat.mul_le_mul_right group (Nat.mul_le_mul_left 9100 l)
  have u := Nat.mul_le_mul_right group a
  have y := Nat.mul_le_mul_left (800000*t*steps) q
  ring_nf at b u y h d ⊢
  omega

theorem cycle_rate (g : Available ω₀ t δ) (v : ScaleOK ω₀ t r) (a : Below x₀.pos)
    (d : x₀.ask.Nonempty) (h : A.shallow r) :
    ((ω₀.cycle A x₀ x₀.ask.card).cost + 110*(n+1))*ω₀.table.group ≤
      8100000*(t*ω₀.steps)*ω₀.table.group +
      800000*(t*ω₀.steps)*(urgent (ω₀.early A x₀ x₀.ask.card).value).card +
      (unitPrice r*motion x₀ (ω₀.cycle A x₀ x₀.ask.card).value)*ω₀.table.group := by
  refine combined ?_ v.small (fresh_time g _) (fresh_time g _) (forecast_ok (A:=A) (F:=x₀.live) (G:=ω₀.table.group) a d).size
  have y := cycle_time ω₀ a d h
  unfold exposure at y
  unfold motion
  rw [Nat.mul_sub]
  omega

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
