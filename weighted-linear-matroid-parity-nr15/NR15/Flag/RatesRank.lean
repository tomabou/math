import NR15.Flag.RatesRoot
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
noncomputable section
namespace NR15.Flag.StaticCost
open NR53 NR53.Repair.Actual.Middle.Veil
open Pinnacle.Express
open Pinnacle.Express.Ledger (L gain rich rich2 logarithm gain_one gain_lower)
open NR15 NR15.Root
open NR53.Wedge.Spin.Deferred.Nested
variable {δ : ℝ} {n d p N H M a b t T k Q j J m r q C R B : ℕ}

namespace Shape
variable (s : Shape N H M)
include s

theorem coarse (dt : 0 < δ) :
    (((64*H)*(64*H):ℕ):ℝ)*(4096*N:ℕ) ≤
      16777216 * ground δ N H M B d := by
  have b : (N:ℝ)*H^2 ≤ ground δ N H M B d :=
    (s.base.trans (expand dt)).trans ground_zero
  push_cast
  linarith only [b]

theorem envelope_rank (dt : 0 < δ) (d₀ : δ ≤ 1) (v : H ≤ B*B)
    (e : d+2*r ≤ 128*(H*H)) (u : r ≤ 2*H*M) :
    Rank.price δ (4096*N) (64*H) (8*M) (d+2*r) ≤ envelope δ N H M B d := by
  have g : 0 ≤ ground δ N H M B d := full_nn.trans ground_zero
  have y := s.span_word dt d₀ v e u
  have p : (logFactor (4096*N):ℝ)+1 ≤ 117*L N^3 :=
    broad_log.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ (rich _) (by norm_num)) (by norm_num))
  have a := s.coarse (B:=B) (d:=d) dt
  have w : ((d+2*r+2*(64*H):ℕ):ℝ)^(5/4+δ) *
      (3*(↑(4096*N:ℕ):ℝ)*((logFactor (4096*N):ℝ)+1)) ≤
        200000000000 * ground δ N H M B d := by
    have m := mul_le_mul y (mul_le_mul_of_nonneg_left p (show (0:ℝ) ≤ 3*(↑(4096*N:ℕ):ℝ)
      by positivity)) (by positivity) (by unfold gain; positivity)
    refine m.trans ?_
    calc
      _ = (135168*3*4096*117) * ground δ N H M B d := by unfold ground;push_cast;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) g
  apply affine_ground dt (c:=71000000000000000) _ (by norm_num)
  unfold Rank.price Canvas.Arc.bill
  split
  · linarith only [a,w,g]
  next heavy =>
    have m : H ≤ 2*(M*M) := by nlinarith
    have l := (s.broad_weight (d:=0) dt d₀ m).trans
      (mul_le_mul_of_nonneg_left (ground_zero (B:=B) (d:=d)) (by norm_num))
    linarith only [a,w,l,g]

end Shape

end NR15.Flag.StaticCost

