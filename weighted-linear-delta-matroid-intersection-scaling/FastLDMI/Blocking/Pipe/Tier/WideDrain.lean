import FastLDMI.Blocking.Pipe.Tier.WidePermits

/-! Charge a direct diagonal flush to the width of the local table. -/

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

def held (C n q : ℕ) (table : Data ℓ N K) := 2000*C*(n*q)*Wall.mass table

theorem drain_cost (a : Permit θ n q C) (l : Mosaic.Layout n ℓ N)
    (h : (table.pending v).length ≤ 2*n) :
    (drain l θ table v).cost ≤ 2000*C*(n*n) + 2000*C*(n*q)*(table.pending v).length := by
  have y : (cut l v table).pending.length ≤ 2*n := by rwa [cut_len]
  have t := flush_time a l.positive le_rfl y
  rw [cut_len] at t
  have u := load_time l h
  have o := stamp_time l v (flush θ (cut l v table)).value.base table.base
  have p := l.positive
  have j := Nat.le_mul_of_pos_left n p
  have w := Nat.le_mul_of_pos_left (n*n) a.charge
  simp only [Wall.drain,load_value,callWith,sendArgs,fields,fetch1,pass1,produce,store1,returnArgs]
  ring_nf at t u o j w ⊢
  omega

theorem lease_cost (a : Permit θ n q C) (l : Mosaic.Layout n ℓ N)
    (h : (table.pending v).length ≤ 2*n) :
    (∀ i, ((lease l θ 0 table v).value.pending i).length ≤ (table.pending i).length) ∧
    (lease l θ 0 table v).cost + held C n q (lease l θ 0 table v).value ≤
      held C n q table + 2000*C*(n*n) + 16*n+40 := by
  have u := length_time (table.pending v)
  simp only [lease,length_value]
  split
  · constructor
    · intro i
      rw [drain_length]
      split <;> omega
    have b := drain_cost a l h
    have f := congrArg (2000*C*(n*q)*·) (drain_mass l θ table v)
    simp only [held,Nat.mul_add] at f ⊢
    scalar_charges
  exact ⟨fun _ => le_rfl,by scalar_charges⟩

end Diagonal
end Wide

end
end FastLDMI.Blocking.Tree.Tier
