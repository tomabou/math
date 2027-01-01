import FastLDMI.Blocking.Pipe.Tree.RoundedProfile

/-! All data-dependent dimensions derive from one counted schedule and its nine integer powers. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

open Boarding
namespace Format
variable {N n p m r C k b a G L w t i j u v e s H : ℕ}
   {θ : MM.Kernels} {d : Curve.Sizes} {x : Curve.Schedule}
   {K : Type} [Field K] [DecidableEq K] {ε ξ η σ τ : ℝ}

variable {z : Kit}

def sizes (z : Kit) (p G : ℕ) := (Curve.dimensions (schedule z p G)).value
def depth (z : Kit) (p : ℕ) := 12*z.depth*scale z.depth p+2
def setup (z : Kit) (p G : ℕ) :=
  2*fetch1+2*arith1+callWith 3+(configure z p G).cost+fields 3+
    callWith 1+(Curve.dimensions (schedule z p G)).cost+3*arith1+callWith 8+produce 2

theorem dimensions (z : Kit) (p G : ℕ) :
    sizes z p G = Curve.plan (schedule z p G).point (scale z.depth p) := by
  rw [sizes,Curve.dimensions_value,base]

theorem capacity (z : Kit) (p G : ℕ) :
    (sizes z p G).capacity = (scale z.depth p)^(12*z.depth) := by
  rw [dimensions]
  simp only [Curve.plan,Curve.Shape.full,precision]

theorem balanced (z : Kit) (p G : ℕ) : Curve.Balanced (sizes z p G) := by
  rw [dimensions]
  exact Curve.plan_balance _ (scale_pos ..)

theorem exactRanks (z : Kit) (p G : ℕ) : Curve.SquareRanks (sizes z p G) := by
  rw [dimensions]
  exact Curve.plan_square ..

theorem operational (a : HasRates z C) (p : ℕ) (g : 0 < G) :
    Archive.Budget (sizes z p G) (schedule z p G) z.kernels (C*scale z.depth p) := by
  have h := rounded a p g
  have s := balanced z p G
  refine ⟨Numeric.rates h,h.basePos,a.core.permit (scale_pos ..) (capacity z p G) (exactRanks z p G).half,?_⟩
  rw [dimensions]
  exact Power.allow _ _ (scale_pos ..)

theorem hits (a : HasRates z C) (p : ℕ) (g : 0 < G) :
    8*min G (p+1) ≤ (sizes z p G).successes ∧
    (sizes z p G).successes ≤ (scale z.depth p)^4 * (8*min G (p+1)) := by
  have h := rounded a p g
  have u := And.intro h.hits h.close
  rw [base] at u
  rw [dimensions]
  exact u

end Format

end
end FastLDMI.Blocking.Tree
