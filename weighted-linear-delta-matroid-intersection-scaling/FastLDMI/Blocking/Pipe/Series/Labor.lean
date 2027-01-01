import FastLDMI.Blocking.Pipe.Series.TrafficBill

/-! The maximal search and playback widths in one period, in elementary scalar operations. -/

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

def store (N : ℕ) := 6*N
def localWork (d : Curve.Sizes) := d.side*(d.localRank+1)
def maxWidth (d : Curve.Sizes) := memoryWidth d.capacity (store d.capacity) + localWork d
def labor (d : Curve.Sizes) (roots requests : ℕ) := width d*units d roots requests

theorem width_bound (h : Curve.Balanced d) : maxWidth d ≤ 300*width d := by
  have w := wide h
  have p := positive_capacity h
  have y : d.side ≤ width d := Nat.le_mul_of_pos_right _ h.localPos
  have z : localWork d = width d + d.side := by unfold localWork width;ring
  unfold maxWidth
  rw [z]
  unfold memoryWidth store
  omega

theorem labor_facts (h : Curve.Balanced d) :
    d.capacity ≤ width d ∧ width d ≤ labor d roots requests ∧
    units d roots requests ≤ labor d roots requests ∧
    d.levels ≤ labor d roots requests ∧ 0 < labor d roots requests := by
  obtain ⟨p,_,b,c⟩ := limits (roots:=roots) (requests:=requests) h
  have z := p.trans_le b
  have t : units d roots requests ≤ labor d roots requests := Nat.le_mul_of_pos_left _ (positive h)
  exact ⟨wide h,Nat.le_mul_of_pos_right _ z,t,c.trans t,z.trans_le t⟩

theorem term_cost (h : Curve.Balanced d)
    (b : gas ≤ 25000*units d roots requests) :
    perTest (maxWidth d) d.trail (7*d.levels+3) gas ≤
      30000000000000*labor d roots requests := by
  have y := width_bound h
  have p := positive h
  have o : Scalar.rate (maxWidth d) ≤ 40000000*width d := by unfold Scalar.rate pumpUnit;omega
  obtain ⟨a,e,u,v⟩ := limits (roots:=roots) (requests:=requests) h
  have k := calls (gas:=gas) h
  have t : gas + 2*maxCalls d.trail (7*d.levels+3) gas + 1 ≤ 530000*units d roots requests :=
    by omega
  refine le_trans (Nat.mul_le_mul t o) ?_
  unfold labor
  ring_nf;omega

theorem test_cost (h : Curve.Balanced d) (b : gas ≤ 25000*units d roots requests)
    (e : num ≤ d.capacity) :
    testCharge (maxWidth d) d.capacity num d.trail (7*d.levels+3) gas ≤
      31000000000000*labor d roots requests := by
  have a := term_cost h b
  obtain ⟨p,w,_,_,t⟩ := labor_facts (roots:=roots) (requests:=requests) h
  have k : searchStep ≤ 100 := by decide
  unfold testCharge runBound
  omega

end Fuel

end
end FastLDMI.Blocking.Tree
