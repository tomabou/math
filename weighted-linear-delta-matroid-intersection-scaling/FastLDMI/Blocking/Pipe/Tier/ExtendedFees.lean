import FastLDMI.Blocking.Pipe.Tier.Approval

/-! Constant padding is absorbed into the leading coefficient before taking a ceiling. -/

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

def constant (r C L : ℕ) (ε : ℝ) : ℝ :=
  (4000000*32768:ℝ)*(Format.constant r C L * (64:ℝ)^ε + 1)

theorem positive (r C L : ℕ) (ε : ℝ) : 0 < constant r C L ε := by
  have h := Format.positive_constant r C L
  unfold constant
  positivity

theorem padded_fee (r C L : ℕ) (h : 0 < ε) (n₀ : 0 < n) :
    4000000*32768*fee (Format.constant r C L) ε (64*n) ≤ fee (constant r C L ε) ε n := by
  let c := Format.constant r C L
  have m := Format.positive_constant r C L
  have a : 1 ≤ (n:ℝ)^ε :=
    Real.one_le_rpow (by exact_mod_cast n₀) h.le
  have b : (fee c ε (64*n):ℝ) ≤ c*(64:ℝ)^ε*(n:ℝ)^ε+1 := by
    unfold fee
    have p := Nat.ceil_lt_add_one (show 0 ≤ c*((↑(64*n:ℕ)):ℝ)^ε by
      unfold c;positivity)
    push_cast at p ⊢
    rw [Real.mul_rpow (by norm_num) (by positivity),←mul_assoc] at p ⊢
    exact p.le
  have y := mul_le_mul_of_nonneg_left (b.trans (add_le_add_right a _))
    (by norm_num : (0:ℝ) ≤ 4000000*32768)
  change 4000000*32768*fee c ε (64*n) ≤ _
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  refine le_trans (b:=constant r C L ε*(n:ℝ)^ε) ?_ (Nat.le_ceil _)
  unfold constant
  change _ ≤ 4000000*32768*(c*64^ε+1)*(n:ℝ)^ε
  linarith

end Schedule
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
