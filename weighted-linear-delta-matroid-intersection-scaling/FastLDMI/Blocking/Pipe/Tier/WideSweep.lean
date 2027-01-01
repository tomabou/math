import FastLDMI.Blocking.Pipe.Tier.WideDrain

/-! The cost of settling every diagonal lane once.  The side length, not the size of the full table, sets the square-root rate. -/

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

theorem sweep_cost (a : Permit θ n q C) (l : Mosaic.Layout n ℓ N)
    (h : Wall.height table (2*n)) (ps : List (Fin ℓ)) :
    (Wall.sweep l θ 0 table ps).cost + held C n q (Wall.sweep l θ 0 table ps).value ≤
      held C n q table + ps.length*(2000*C*(n*n)+16*n+80)+6 := by
  induction ps generalizing table with
  | nil =>
    simp only [Wall.sweep,List.length_nil,zero_mul]
    scalar_charges
  | cons p ps ih =>
    obtain ⟨e,w⟩ := lease_cost a l (h p)
    have b := ih (table:=(Wall.lease l θ 0 table p).value) (fun i => (e i).trans (h i))
    simp only [Wall.sweep,List.length_cons,Nat.add_mul,one_mul]
    scalar_charges

theorem settle_cost (a : Permit θ n q C) (l : Mosaic.Layout n ℓ N)
    (y : 0 < N) (h : Wall.height table (2*n)) :
    (Wall.settle l θ 0 table).cost ≤ held C n q table + 2000*C*(ℓ*(n*n)) + 150*N := by
  have c := sweep_cost a l h (Activation.lane ℓ true).value
  rw [Activation.lane_length] at c
  have b := (Nat.le_mul_of_pos_left ℓ l.positive).trans l.covers.le
  have u := l.covers
  simp only [Wall.settle,Activation.lane_time,fields,callWith,produce,sendArgs,pass1,returnArgs,
    store1,fetch1]
  ring_nf at c u ⊢
  omega

end Diagonal
end Wide

end
end FastLDMI.Blocking.Tree.Tier
