import FastLDMI.Blocking.Pipe.Tier.ExtendedFees

/-! A common fee suffices for all intermediate and large goals. -/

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

def expense (d : Curve.Sizes) (x : Curve.Schedule) (C k L b : ℕ) :=
  2000*(d.capacity+1)^2 + 1000000*executionFee d x C k L b

theorem lower (d : Curve.Sizes) (x : Curve.Schedule) (C k L b i u A : ℕ)
    (r : b ≤ 2*i+6*u) :
    A + 1000*(d.capacity+1)^2 + expense d x C k L b ≤
    4000000*(A + (1000*(d.capacity+1)^2 + executionFee d x C k L (2*i+(u+u)))) := by
  have m := Nat.mul_le_mul_left (costByLabel d C) r
  unfold expense executionFee
  simp only [Nat.mul_add,Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 6] at m ⊢
  omega

theorem absorb (r C L : ℕ) (h : 0 < ε) (v : 0 < n) (m w u : ℕ) :
    4000000*budget (fee (Format.constant r C L) ε (64*n)) (64*n) (8*m) (8*w) u ≤
    budget (fee (constant r C L ε) ε n) n m w u := by
  unfold budget
  refine le_trans ?_ (Nat.mul_le_mul_right _ (padded_fee r C L h v))
  rw [mul_assoc 4000000 32768]
  ring_nf
  omega

theorem total (h : 0 < ε) (v : suitable ε z.depth) (a : Supply z E C L)
    (g : 0 < G) (l : G ≤ n) (r : n ≤ m^2) (t₀ : G ≤ w^2)
    (c : i ≤ G) (r₀ : b ≤ 2*i+6*u) :
    prep z E n G + expense (size z n G) (slots z n G) (charge z C n) (height z n)
      (tail z C L n w) b ≤ budget (fee (constant z.depth C L ε) ε n) n m w u := by
  have y := (padded (show 0+1 ≤ n by omega) g)
  have q := hits_bound a g l
  have k : i ≤ (size z n G).successes := by omega
  have f := Format.total (L:=L) (i:=u) v a.valid.rates y.2.2 y.2.1.le
    (inflate r) (inflate t₀) k
  exact (Nat.add_le_add_right (prep_cost z E n G) _).trans
    ((lower _ _ _ _ _ _ _ _ _ r₀).trans
      ((Nat.mul_le_mul_left _ f).trans (absorb _ _ _ h (g.trans_le l) _ _ _)))

end Schedule
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
