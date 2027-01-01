import FastLDMI.Blocking.Pipe.Series.ForwardPrice

/-! Combine the scalar controller and the recovery pass before adding the batched column service. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

namespace Fuel
variable {p requests roots ticks names extra depth limit gas W num runs : ℕ}

def scaled (d : Curve.Sizes) (roots requests : ℕ) :=
  searches d.capacity * labor d roots requests

theorem scale (h : Curve.Balanced d) :
    labor d roots requests ≤ scaled d roots requests :=
  Nat.le_mul_of_pos_left _ (search_pos d.capacity)

theorem route (h : Curve.Balanced d) {y : Spool.Bill (Fin N)}
    (b : totalGas d.levels d.trail (7*d.levels+3) y ≤ 25000*units d roots requests)
    (e : num ≤ d.capacity) :
    Setup.routedWork d.capacity (store d.capacity) num d.levels d.trail d.levels (localWork d) y ≤
      36000000000000*scaled d roots requests := by
  have a := forward h b e
  have p := playback h (weight h b) e
  have o := boot (roots:=roots) (requests:=requests) h
  have z := scale (roots:=roots) (requests:=requests) h
  rw [Nat.mul_left_comm (searches d.capacity)] at a
  change _ ≤ 32000000000000*scaled d roots requests at a
  unfold Setup.routedWork procedureWork
  unfold maxWidth at a p
  dsimp only
  omega

theorem probing (h : Curve.Balanced d) (n : Curve.SquareRanks d) :
    d.capacity*d.globalRank ≤ labor d roots requests := by
  unfold labor units
  rw [←mul_assoc,width_full h,mul_assoc]
  exact Nat.mul_le_mul_left _ ((small h n).trans
    (Nat.mul_le_mul_left _ (limits (roots:=roots) (requests:=requests) h).2.1))

theorem restoration (h : Curve.Balanced d) (n : Curve.SquareRanks d) (e : z ≤ d.globalRank)
    (b : ticks ≤ 25000*units d roots requests) :
    50 + 2000*(d.capacity+1)*(2*ticks+(z+1)+1) ≤
      250000000*labor d roots requests := by
  obtain ⟨a,p,w,y,t⟩ := labor_facts (roots:=roots) (requests:=requests) h
  have s := Nat.mul_le_mul a b
  have i := Nat.mul_le_mul_left d.capacity e
  have j := probing (roots:=roots) (requests:=requests) h n
  have k := global_le h
  rw [Nat.mul_left_comm (width d)] at s
  change _ ≤ 25000*labor d roots requests at s
  ring_nf at s i b j ⊢
  omega

theorem priced (h : Numeric.Rates x C d) (p : 0 < x.base) :
    scaled d roots requests*d.bulk ≤
      searches d.capacity * columnCost x C * demand d roots requests := by
  rw [scaled,labor,units]
  exact le_trans (le_of_eq (by ring : _ = searches d.capacity *
    (width d*d.levels*d.bulk) * demand d roots requests))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (dp6 h p)))

end Fuel

end
end FastLDMI.Blocking.Tree
