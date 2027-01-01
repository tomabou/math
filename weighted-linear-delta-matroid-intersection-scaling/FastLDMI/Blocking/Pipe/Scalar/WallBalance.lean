import FastLDMI.Blocking.Pipe.Scalar.ArrivalBudget

/-! The two exact grid regimes supply either one free slab flush per success or enough pending rank. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

def supportCost (d : Curve.Sizes) :=
  if d.levels = d.localRank then d.side*d.side else 0

structure Allowance (d : Curve.Sizes) : Prop where
  localHeight : d.localRank ≤ d.side
  spare : d.side*d.side ≤ supportCost d + d.capacity*d.globalRank*d.localRank
  total : d.levels*supportCost d*d.successes ≤ d.capacity*d.capacity*d.localRank

theorem local_height (y : Curve.Balanced d) (n : Curve.SquareRanks d) : d.localRank ≤ d.side := by
  have p : d.localRank*d.levels ≤ d.capacity := by
    rw [←n.half]
    exact Nat.mul_le_mul y.rank (y.depth.trans y.rank)
  rw [←y.slabs] at p
  exact (Nat.mul_le_mul_right_iff y.top).mp p

theorem wall_balance (y : Curve.Balanced d) (n : Curve.SquareRanks d)
    (p : d.levels=d.localRank ∨ d.levels*d.levels*d.localRank=d.globalRank) :
    Allowance d := by
  refine ⟨local_height y n,?_,?_⟩
  · unfold supportCost
    split
    · omega
    rename_i h
    have k := p.resolve_left h
    rw [zero_add]
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos y.top y.top)).mp
    calc
      _ = (d.side*d.levels)*(d.side*d.levels) := by ring
      _ = d.capacity*(d.globalRank*d.globalRank) := by rw [y.slabs,n.half]
      _ = d.capacity*d.globalRank*(d.levels*d.levels*d.localRank) := by rw [k];ring
      _ ≤ _ := le_of_eq (by ring)
  · unfold supportCost
    split
    · rename_i h
      rw [←n.square,←y.slabs,h]
      exact le_of_eq (by ring)
    simp

theorem allow (g : Curve.Shape) (b : ℕ) (p : 0 < b) : Allowance (Curve.plan g b) := by
  apply wall_balance (Curve.plan_balance g p) (Curve.plan_square ..)
  simp only [Curve.plan]
  rcases le_total g.room (3*g.granularity-g.level) with h|h
  · exact Or.inl (by rw [Curve.Shape.depth,min_eq_left h])
  right
  rw [←pow_add,←pow_add,Curve.Shape.depth,min_eq_right h]
  have t := g.ok
  rw [Curve.Shape.half,Curve.Shape.room]
  congr 1
  omega

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
