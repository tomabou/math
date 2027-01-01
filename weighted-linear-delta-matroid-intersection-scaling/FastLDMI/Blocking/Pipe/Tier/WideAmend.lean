import FastLDMI.Blocking.Pipe.Tier.WideSweep

/-! A single correction with all local pending buffers cleared.  Charge the scatter separately from each diagonal product. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section



open OAI.LinearAlgebra.MatrixExponent
open Boarding Format
namespace Wide
variable {r N n C L M G p b u v w m a q k t i j : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {z : Kit} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}

open Wall
namespace Diagonal
variable {ℓ : ℕ} {l : Mosaic.Layout n ℓ N} {v : Fin ℓ}
  {table : Wall.Data ℓ N K} {f : Fin k → Fin N}

theorem empty_mass (h : Wall.height table 0) : Wall.mass table = 0 := by
  exact Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (h i))

theorem shallow (h : Wall.height table 0) (t : ℕ) : Wall.height table t := by
  intro i
  exact (h i).trans (Nat.zero_le _)

theorem amend_cost (v : Permit θ n q C) (l : Mosaic.Layout n ℓ N) (h : Function.Injective f)
    (u : 0 < N) (d : Wall.height table 0) (a : Rect K N k) (b : Rect K k N) :
    (Wall.amend l θ 0 table f a b).cost ≤
      2000*C*(ℓ*(n*n))+2000*C*(n*q)*k+300*N*(k+1) := by
  have y := Wall.extend_depth l h (shallow d n) a b (List.nodup_finRange k)
  have p := settle_cost v l u y
  obtain ⟨w,_,t⟩ := Wall.extend_bounds l table f a b (List.nodup_finRange k)
  simp only [held,w,List.length_finRange,empty_mass d,zero_add] at p t
  have j := Nat.le_mul_of_pos_left k u
  simp only [Wall.amend,Activation.lane_time,Activation.lane,if_true,callWith,sendArgs,fields,
    fetch1,pass1,returnArgs,produce,store1,test1,arith1,push1,formNode]
  ring_nf at j t p ⊢
  omega

end Diagonal
end Wide

end
end FastLDMI.Blocking.Tree.Tier
