import FastLDMI.Blocking.Pipe.Scalar.SweepRun

/-! The actual scan work telescopes against the sum of current tentative prefix lengths, even if a position is never queried again. -/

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

theorem deposit_time : (deposit h offer).cost ≤ 12 := by
  unfold deposit;split <;> simp only <;> scalar_charges

theorem down_time (g : A.shallow r) :
    (down A F U m u α₀).cost + unitPrice r * volume univ (down A F U m u α₀).value.pos ≤
    (180+unitPrice r) + unitPrice r * volume univ α₀.pos := by
  let a := bid A F U u m (α₀.pos u) (α₀.cash u) α₀.pick
  have e : a.cost + unitPrice r*a.value.pos ≤ 90+unitPrice r+unitPrice r*α₀.pos u :=
    bid_price g
  have b := congrArg (unitPrice r * ·) (vol_change α₀.pos u a.value.pos)
  have t := deposit_time (h:=α₀.cash) (offer:=a.value)
  simp only [mul_add] at b
  unfold a at e b t
  simp only [down,Sweep.record];scalar_charges

def spanCost (r n : ℕ) := (320+unitPrice r)*(n+1)

theorem sweep_time (g : A.shallow r) :
    (sweep A F U m p h).cost + unitPrice r*volume univ (sweep A F U m p h).value.pos ≤
      spanCost r n + unitPrice r*volume univ p := by
  have t := stride_bill (step:=down A F U m) (Φ:=fun y => unitPrice r*volume univ y.pos)
    (fun i v => down_time g) (lane n false).value (loadCash p h).value
  rw [lane_length] at t
  simp only [sweep,lane_time,loadCash,clone_eq,alloc_eq,spanCost,mul_add,mul_one,add_mul] at t ⊢
  scalar_charges

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
