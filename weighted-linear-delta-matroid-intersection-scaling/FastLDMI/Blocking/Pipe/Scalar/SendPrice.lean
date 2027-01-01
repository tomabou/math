import FastLDMI.Blocking.Pipe.Scalar.InquiryCredits

/-! An ordinary survey spends a unit for each job or permanently retired cursor block, plus the fixed sweep cost. A new survey has at most the full number of blocks per requested job. -/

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

theorem send_extra (y : Inquiry n N V W K) (F : Finset (Fin n)) (p : CursorMap n) :
    (y.send F p).cost ≤
      (y.table.run (F.image y.slot) (y.padded p) y.steps).cost + 100*(N+1) := by
  have t := y.fits
  simp only [send,jobs_eq,scatter_eq,gather_eq]
  scalar_charges

theorem send_time (g : Available ω₀ t δ) (F : Finset (Fin n)) (p : CursorMap n) :
    (ω₀.send F p).cost*ω₀.table.group + 376000*t*volume F (ω₀.send F p).value ≤
      376000*t*(volume F p + F.card) + 376700*t*(ω₀.steps*ω₀.table.group) := by
  have y := Survey.run_cost g.cost g.enough g.steps (F.image ω₀.slot) (ω₀.padded p)
  rw [send_credit,lift_credit,card_image_of_injective _ ω₀.injective] at y
  have h := g.charge (send_extra ω₀ F p)
  rw [show 376700*t*(ω₀.steps*ω₀.table.group) =
      376500*t*(ω₀.steps*ω₀.table.group) + 200*t*(ω₀.steps*ω₀.table.group) by ring]
  omega

theorem fresh_raw (g : Available ω₀ t δ) (F : Finset (Fin n)) :
    (ω₀.fresh F).cost*ω₀.table.group ≤
      376000*t*(ω₀.steps*F.card + F.card) + 376900*t*(ω₀.steps*ω₀.table.group) := by
  have h := send_time g F (fun _ => ω₀.steps)
  rw [show volume F (fun _ => ω₀.steps) = ω₀.steps*F.card by simp [volume,mul_comm]] at h
  have e : (ω₀.fresh F).cost ≤ (ω₀.send F (fun _ => ω₀.steps)).cost + 100*(N+1) := by
    have t := ω₀.fits
    simp only [fresh,alloc_eq];scalar_charges
  have y := g.charge e
  rw [show 376900*t*(ω₀.steps*ω₀.table.group) =
      376700*t*(ω₀.steps*ω₀.table.group) + 200*t*(ω₀.steps*ω₀.table.group) by ring]
  omega

theorem fresh_time (g : Available ω₀ t δ) (F : Finset (Fin n)) :
    (ω₀.fresh F).cost*ω₀.table.group ≤
      800000*t*ω₀.steps*(F.card+ω₀.table.group) := by
  refine le_trans (fresh_raw g F) ?_
  have y := Nat.mul_le_mul_left t (Nat.le_mul_of_pos_left F.card g.steps)
  ring_nf at y ⊢
  omega

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
