import FastLDMI.Blocking.Pipe.Scalar.ForecastCorrect

/-! A forecast uses O((B+1)(n+1)(r+1)) scalar operations on a slab of width n with at most r buffered diagonal updates. -/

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

variable {choice other : Option (Fin n)} {offer : Bid n}

variable {α₀ α₁ : Sweep n}

variable {β₀ β₁ β₂ : Plan n}

theorem forecast_raw (a : Below p) (d : U.Nonempty) (g : A.shallow r) :
    (forecast A F U p G U.card).cost ≤
    60*(n+1) + (8*G+1)*buyPrice r n + unitPrice r*stake G n := by
  have t := buy_time (F:=F) g (bank_valid a) (bank_fuel (p:=p) (G:=G) d)
  have e : (buy A F U U.card (8*G+1) (bank U p G)).cost ≤
      (8*G+1)*buyPrice r n + unitPrice r*stake G n := by
    rw [bank_total] at t
    apply (Nat.mul_le_mul_left_iff (card_pos.mpr d)).mp
    refine le_trans t (le_of_eq ?_)
    ring
  simp only [forecast,openBank_eq]
  scalar_charges

theorem forecast_time (a : Below p) (d : U.Nonempty) (g : A.shallow r) :
    (forecast A F U p G U.card).cost ≤ 7900*(G+1)*(n+1)*(r+1) := by
  refine le_trans (forecast_raw a d g) ?_
  unfold buyPrice trialPrice spanCost unitPrice stake
  ring_nf
  omega

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
