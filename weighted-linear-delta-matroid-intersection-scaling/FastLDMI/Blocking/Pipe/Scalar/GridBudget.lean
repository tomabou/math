import FastLDMI.Blocking.Pipe.Scalar.Sizes

/-! Aggregate the exact DP6 and DP7 product clocks under their respective dispatch bounds. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open OAI.LinearAlgebra.MatrixExponent Finset
noncomputable section
namespace Curve

variable {K : Type} [Field K] [DecidableEq K] {r j m n p k : ℕ}

namespace Shape
variable (g : Shape)

def columnCalls := g.hits+2*g.depth
def checkCalls := 2*g.hits+g.depth

theorem cp : g.columnCalls+g.pull = g.full := by
  have h := g.cancel.2.2.2.2.1
  unfold columnCalls;omega

theorem nc : g.columnCalls + (g.columnPrice+1) = g.target+1 := by
  have h := g.cancel.2.2.2.2.2.1
  unfold columnCalls;omega

theorem np : g.checkCalls + (g.checkPrice+1) = g.target+1 := by
  have h := g.cancel.2.2.2.2.2.2
  unfold checkCalls;omega

end Shape

def ceiling (x : Schedule) := x.base^(x.point.target+1)

theorem bound_times {g : Shape} {b M d t c : ℕ} {xs : List ℕ}
    (budget : xs.length ≤ M*b^d) (limit : ∀ y ∈ xs, y ≤ c*b^t)
    (exactCost : d+t = g.target+1) :
    xs.sum ≤ M*c*b^(g.target+1) := by
  have aux (ys : List ℕ) (h : ∀ y ∈ ys, y ≤ c*b^t) : ys.sum ≤ ys.length*(c*b^t) := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have a := h y (by simp)
      have z := ih (fun y e => h y (List.mem_cons_of_mem _ e))
      rw [List.sum_cons,List.length_cons,Nat.add_mul,one_mul];omega
  calc
    _ ≤ xs.length*(c*b^t) := aux _ limit
    _ ≤ M*b^d*(c*b^t) := Nat.mul_le_mul_right _ budget
    _ = _ := by rw [← exactCost,pow_add];ring

theorem quota (x : Schedule) (p : 0 < x.base) {C a : ℕ} :
    a*x.base^x.point.pull ≤ C*x.base^x.point.full ↔
      a ≤ C*x.base^x.point.columnCalls := by
  conv_lhs => rhs; rw [← x.point.cp,pow_add,← mul_assoc]
  exact Nat.mul_le_mul_right_iff (by positivity)

theorem round_bound {C G : ℕ} {x : Schedule} (w : Rounded n G r C x) :
    (ceiling x)^2 ≤ ((2^(12*r)*n)^4)*x.base^6*G := by
  have k := x.point.dimensions.2.2.2.2.2.2
  have z : (ceiling x)^2 =
      (x.base^x.point.full)^4*x.base^2*x.base^x.point.hits := by
    unfold ceiling Shape.target
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    congr 1;omega
  rw [z]
  calc
    _ ≤ (2^(12*r)*n)^4*x.base^2*(x.base^4*G) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left w.upper _)) w.close
    _ = _ := by ring

end Curve

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
