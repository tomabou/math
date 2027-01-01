import FastLDMI.Blocking.Pipe.Scalar.DenseCost

/-! Concrete allocation of DP6 and DP7 tile budgets from the finite seed menu. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

def columnCalls (d : Curve.Sizes) := d.successes*d.levels*d.levels
def checkCalls (d : Curve.Sizes) := d.successes*d.successes*d.levels

def columnCost (x : Curve.Schedule) (C : ℕ) := (C+2000)*x.base^(x.point.columnPrice+1)
def checkCost (x : Curve.Schedule) (C : ℕ) := (C+2000)*x.base^(x.point.checkPrice+1)
def account (x : Curve.Schedule) (C : ℕ) := (C+2000)*Curve.ceiling x

structure Rates (x : Curve.Schedule) (C : ℕ) (d : Curve.Sizes) : Prop where
  shape : Curve.Balanced d
  exactRanks : Curve.SquareRanks d
  columns : TileRule x.seeds.columns x.base d.capacity d.bulk d.globalRank (columnCost x C)
  pointers : TileRule x.seeds.pointers x.base d.trail d.group d.globalRank (checkCost x C)
  area : d.bulk*columnCalls d = d.capacity
  balance : d.trail*d.group*checkCalls d = d.capacity*d.capacity
  columnPay : columnCalls d*columnCost x C = account x C
  checkPay : checkCalls d*checkCost x C = account x C
  ceiling : d.capacity*d.capacity*d.localRank*x.base = Curve.ceiling x

theorem rates (h : Curve.Rounded n G r C x) : Rates x C (Curve.dimensions x).value := by
  rw [Curve.dimensions_value]
  refine ⟨Curve.plan_balance _ h.basePos,Curve.plan_square ..,enough_rule (enough_columns _) h.tools.columns h.basePos,
    enough_rule (enough_pointers _) h.tools.pointers h.basePos,?_,?_,?_,?_,?_⟩
  · simp only [columnCalls,Curve.plan,← pow_add]
    congr 1
    have := x.point.cp
    unfold Curve.Shape.columnCalls at this
    omega
  · simp only [checkCalls,Curve.plan,← pow_add]
    congr 1
    have := x.point.cancel
    omega
  · rw [columnCost,account,Curve.ceiling,←x.point.nc,pow_add]
    simp only [columnCalls,Curve.plan,Curve.Shape.columnCalls,two_mul,pow_add]
    ring
  · rw [checkCost,account,Curve.ceiling,←x.point.np,pow_add]
    simp only [checkCalls,Curve.plan,Curve.Shape.checkCalls,two_mul,pow_add]
    ring
  · simp only [Curve.plan,Curve.ceiling,Curve.Shape.target,two_mul,pow_add,pow_one]

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
