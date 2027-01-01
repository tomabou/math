import FastLDMI.Blocking.Pipe.Tier.PowerKit

/-! The quarter-rank tiling obeys both its selected rectangular cost and the nested elimination bound. -/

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
namespace Epoch
namespace Schedule
variable {r N n C L M G p b u v w m a q k t i j : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {z : Kit} {π : Plan} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}

def quarter (x : Curve.Schedule) :=
  MM.Bank.repeated x.base (3*x.point.granularity)

theorem quarter_eq (z : Kit) (p G : ℕ) :
    quarter (schedule z p G) = ⟨(scale z.depth p)^(3*z.depth),3+6*(3*z.depth)⟩ := by
  rw [quarter,precision,base,MM.Bank.repeated_eq]

theorem global_eq (z : Kit) (p G : ℕ) :
    (sizes z p G).globalRank = (scale z.depth p)^(6*z.depth) := by
  rw [dimensions]
  simp only [Curve.plan,Curve.Shape.half,precision]

theorem small (z : Kit) (p G : ℕ) :
    (quarter (schedule z p G)).value * (quarter (schedule z p G)).value =
      (sizes z p G).globalRank := by
  rw [global_eq,quarter_eq]
  simp only [←pow_add,show 3*z.depth+3*z.depth=6*z.depth by omega]

theorem fast (h : Supply z E C L) (p : ℕ) (v : 0 < G) :
    let d := sizes z p G
    let x := schedule z p G
    Tall.Quick z.kernels E x.base d.capacity d.globalRank (quarter x).value
      (C*scale z.depth p) := by
  have t := scale_pos z.depth p
  refine ⟨(operational h.valid.rates p v).permit,
    nested h.valid.rates.core t (global_eq z p G) (small z p G),?_⟩
  obtain ⟨j,a,u⟩ := h.multiply
  have e := enough_rule (by constructor <;> omega) a t
  rw [capacity,global_eq,quarter_eq,base]
  let b := scale z.depth p
  have y : (j+2000)*b^(18*z.depth+1) ≤ C*b*(b^(12*z.depth)*b^(6*z.depth)) := by
    rw [pow_succ,←pow_add,show 12*z.depth+6*z.depth = 18*z.depth by omega]
    exact (Nat.mul_le_mul_right _ u).trans (le_of_eq (by ring))
  refine ⟨e.area.trans y,e.work.trans y,?_⟩
  intro V W K inst x rs cs m n l
  obtain ⟨o,q⟩ := e.run x rs cs m n l
  exact ⟨o,q.trans y⟩

end Schedule
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
