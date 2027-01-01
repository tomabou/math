import FastLDMI.Blocking.Pipe.Tier.Quick

/-! Activate short deferred epochs only when the number of responses can exceed the global rank. -/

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

def plan (E : MM.Seed) (x : Curve.Schedule) (d : Curve.Sizes) (G : ℕ) : MM.Result Plan :=
  let q := quarter x
  ⟨⟨E,q.value,if d.globalRank < G then d.localRank/16 else 0⟩,
    fields 3+fields 9+callWith 2+arith1+q.cost+test1+arith1+produce 3⟩

def Useful (n G M : ℕ) :=
  (G^2 ≤ n ∧ M^2*G ≤ n) ∨ (n ≤ G^2 ∧ M^2 ≤ G)

theorem Useful.square (u : Useful n G M) (v : 0 < G) (l : G ≤ n) : M^2 ≤ n :=
  u.elim (fun m => (Nat.le_mul_of_pos_right _ v).trans m.2) (fun m => m.2.trans l)

theorem Useful.case (u : Useful n G M) (y : n ≤ q*q) (l : q < G) : M^2 ≤ G := by
  rcases u with m|m
  · have t := Nat.mul_self_le_mul_self_iff.mp (by simpa [pow_two] using m.1.trans y)
    omega
  exact m.2

theorem Useful.pay (u : Useful n G M) (y : n ≤ q*q)
    (h : G ≤ p*p) (l : G ≤ q) : M*G ≤ q*p := by
  rcases u with m|m
  · rw [←Nat.pow_le_pow_iff_left (n:=2) (by decide),mul_pow,mul_pow,pow_two G,pow_two q,pow_two p,
      ←mul_assoc]
    exact Nat.mul_le_mul (m.2.trans y) h
  have b := Nat.mul_self_le_mul_self_iff.mp
    (show M*M ≤ p*p by rw [←pow_two];exact m.2.trans h)
  rw [mul_comm M G]
  exact Nat.mul_le_mul l b

end Schedule
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
