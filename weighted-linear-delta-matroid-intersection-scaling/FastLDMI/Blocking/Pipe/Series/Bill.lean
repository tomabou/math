import FastLDMI.Blocking.Pipe.Series.Margins

/-! Absorb all row-processing and speculative requests in the same invoice bound. -/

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

def demand (d : Curve.Sizes) (roots requests : ℕ) := roots + requests + d.trail
def units (d : Curve.Sizes) (roots requests : ℕ) := d.levels*demand d roots requests

theorem freight_unit (v : Census) (c : v.controlled m) : freight v ≤ 6000*(m+1) := by
  simp only [freight,loadB]
  unfold Census.controlled serialBudget at c
  omega

theorem freight_total (vs : List Census) (c : ∀ v ∈ vs, Census.controlled m v) :
    (vs.map freight).sum ≤ vs.length*(6000*(m+1)) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add (ih (fun w s => c w (.tail _ s))) (freight_unit v (c _ (.head _)))

theorem limits (h : Curve.Balanced d) :
    0 < demand d roots requests ∧ d.trail ≤ demand d roots requests ∧
      demand d roots requests ≤ units d roots requests ∧
      d.levels ≤ units d roots requests := by
  have y := positive_trail h
  have a : 0 < demand d roots requests := by unfold demand;omega
  exact ⟨a,by unfold demand; omega,Nat.le_mul_of_pos_left _ h.top,Nat.le_mul_of_pos_right _ a⟩

theorem per_load (h : Curve.Balanced d) {vs : List Census} (a : vs.length = d.levels)
    (c : ∀ v ∈ vs, Census.controlled (2*roots+2*requests+d.levels) v) :
    (vs.map freight).sum ≤ 24000*units d roots requests := by
  have b := depth_le h
  have z := positive_trail h
  have r := freight_total vs c
  rw [a] at r
  refine r.trans ?_
  rw [units,mul_left_comm 24000]
  apply Nat.mul_le_mul_left
  unfold demand
  omega

theorem total (h : Curve.Balanced d) {y : Spool.Bill (Fin N)}
    (a : y.ticks ≤ 24000*units d roots requests + 2*requests+4*requests)
    (b : y.full ≤ requests) (c : y.columns.card ≤ roots) :
    totalGas d.levels d.trail (7*d.levels+3) y ≤ 25000*units d roots requests := by
  obtain ⟨_,e,u,v⟩ := limits (roots:=roots) (requests:=requests) h
  have k : requests ≤ demand d roots requests := by unfold demand;omega
  have z := depth_le h
  have p := Nat.mul_le_mul_left d.levels
    (show y.full + y.columns.card ≤ demand d roots requests by unfold demand;omega)
  have s := Nat.mul_le_mul_left d.levels
    (show d.trail + 2*d.levels ≤ 3*demand d roots requests by omega)
  rw [mul_left_comm d.levels 3] at s
  simp only [totalGas,Spool.Bill.gas,sdiff_empty,Spool.slack,add_mul,mul_assoc]
  unfold units at *
  omega

end Fuel

end
end FastLDMI.Blocking.Tree
