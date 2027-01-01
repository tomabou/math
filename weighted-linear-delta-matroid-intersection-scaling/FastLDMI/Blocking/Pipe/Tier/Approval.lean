import FastLDMI.Blocking.Pipe.Tier.Padding

/-! Rounded physical input dimensions preserve the final-step allowance. -/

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

def tail (z : Kit) (C L n w : ℕ) :=
  endFee L (envelope z.depth C (pad n)) (64*n) (8*w)

theorem inflate (t : n ≤ m^2) : 64*n ≤ (8*m)^2 := by
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ t

theorem last (h : Supply z E C L) (u : p+1 ≤ n) (v : n ≤ m^2)
    (g : 0 < G) (l : G ≤ w^2) :
    LastRule (actual (size z n G)) z.kernels K (min G (p+1))
      (tail z C L n w) := by
  obtain ⟨i,j,a⟩ := padded u g
  exact (h.valid.last j.le (inflate v) a (inflate l)).mono (by omega)

def prep (z : Kit) (E : MM.Seed) (n G : ℕ) :=
  fields 5 + fields 3 + 5*arith1 + setup z (pad n) (64*G) + callWith 4 +
    (plan E (slots z n G) (size z n G) G).cost + callWith 12 + produce 2

theorem prep_cost (z : Kit) (E : MM.Seed) (n G : ℕ) :
    prep z E n G ≤ setup z (pad n) (64*G) + 1000*((size z n G).capacity+1)^2 := by
  have h : z.depth ≤ (size z n G).capacity := by
    have v : 2 ≤ scale z.depth (pad n) := by
      have a := scale_pos z.depth (pad n)
      unfold Format.scale at *
      omega
    rw [size,capacity]
    exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
      (show z.depth ≤ 12*z.depth by omega))).trans (Nat.pow_le_pow_left v _)
  have e : (size z n G).capacity+1 ≤ ((size z n G).capacity+1)^2 := by nlinarith
  simp only [prep,plan,slots,quarter_eq,fields,callWith,sendArgs,produce,
    returnArgs,arith1,test1,fetch1,store1,pass1]
  omega

end Schedule
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
