import FastLDMI.Crossing.Token
import FastLDMI.Repair.Barrier

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}


open Harvest
variable {m : Node k V → Node k V} {w : Unroll.Path P U s}

open Repair
def adjusted (w : Unroll.Path P U s) (n : Fin (k+1)) (i j : V) : ℤ :=
  (w.x n.val).q j + across s i n.val

def gauge (w : Unroll.Path P U s) (m : Node k V → Node k V) (Z : Finset V)
    (n : Fin (k+1)) (i : V) (p : ℤ) := ∑ j ∈ here w m Z n i, meter p (adjusted w n i j)

def pot (w : Unroll.Path P U s) (m : Node k V → Node k V) (Z : Finset V)
    (n : Fin (k+1)) (i : V) (p : ℤ) :=
  if n = 0 then 0 else min 4 (gauge w m Z n i p)

theorem gauge_nn (w : Unroll.Path P U s) (m : Node k V → Node k V) (Z : Finset V)
    (n : Fin (k+1)) (i : V) (p : ℤ) : 0 ≤ gauge w m Z n i p :=
  sum_nonneg fun _ _ => (meter_range ..).1

theorem range_pot (w : Unroll.Path P U s) (m : Node k V → Node k V) (Z : Finset V)
    (n : Fin (k+1)) (i : V) (p : ℤ) :
    0 ≤ pot w m Z n i p ∧ pot w m Z n i p ≤ 4 ∧ pot w m Z n i p ≤ gauge w m Z n i p := by
  have := gauge_nn w m Z n i p
  rw [pot]; split <;> omega

theorem pot_eq {p : ℤ} (d : (here w m Z a.succ i).card ≤ 2) :
    pot w m Z a.succ i p = gauge w m Z a.succ i p := by
  have e : gauge w m Z a.succ i p ≤ ∑ _j ∈ here w m Z a.succ i, (2:ℤ) :=
    sum_le_sum fun _ _ => (meter_range ..).2
  simp only [sum_const,nsmul_eq_mul] at e
  rw [pot,if_neg (Fin.succ_ne_zero _),min_eq_right (by omega)]

theorem adj_off (u : i ∉ (s a).scope) (t : j ∉ (s a).scope) :
    adjusted w a.succ i j = adjusted w a.castSucc i j := by
  simp [(w.step a).price,adjusted,across_step,u,t]

theorem adj_on (u : i ∈ (s a).scope) (t : j ∈ (s a).scope) :
    adjusted w a.succ i j =
      adjusted w a.castSucc i j + if j = (s a).hub then 2*(s a).len else 0 := by
  have := positive (w:=w) a
  simp only [adjusted,Fin.val_succ,Fin.val_castSucc,(w.step a).price,if_pos t,across_step,
    if_pos u,Nat.cast_add]
  split <;> omega

namespace Pass
variable (r : Pass w Z m)
include r

theorem pot_off (u : i ∉ (s a).scope) (p : ℤ) :
    pot w m Z a.castSucc i p ≤ pot w m Z a.succ i p := by
  by_cases d : a.castSucc = 0
  · rw [pot,if_pos d]
    exact (range_pot ..).1
  have z : gauge w m Z a.castSucc i p = gauge w m Z a.succ i p := by
    refine sum_congr (Subset.antisymm (r.static_before u d) (r.static_after u)) ?_
    intro j b
    exact congrArg (meter p) (adj_off (w:=w) (j:=j) u (fun t => u ((in_after b).mp t))).symm
  rw [pot,pot,if_neg d,if_neg (Fin.succ_ne_zero _),z]

end Pass


end
end FastLDMI.Crossing
