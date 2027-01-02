import NR15.Flag.RatesArchive
import NR15.Root.MdFolioFunds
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

theorem broad_log : (logFactor (4096*N):ℝ)+1 ≤ 117*L N := by
  have v : logFactor (4096*N) ≤ 116*logFactor (36*N) := by
    simpa only [show 115+1=116 by decide] using
      (logFactor_scale (n:=36*N) (k:=115) (m:=4096*N) (by omega))
  have t : (logFactor (4096*N):ℝ) ≤ 116*(logFactor (36*N):ℝ) := by exact_mod_cast v
  unfold L
  linarith

theorem affine (dt : 0 < δ) {x c : ℝ}
    (z : x ≤ c*full δ N H M d 0) (w : c ≤ 300000000000000000) :
    x ≤ envelope δ N H M H d := by
  have a : c ≤ 300000000000000000*coeff δ := by
    linarith only [w,show 1 ≤ coeff δ from NR53.Recovery.Mid.Fir.Fast.Rates.one_le dt]
  refine z.trans ((mul_le_mul_of_nonneg_right a full_nn).trans ?_)
  rw [factor]
  exact le_of_eq (by unfold full gain L size coeff;push_cast;ring)

namespace Shape
variable (s : Shape N H M)
include s

theorem broad_weight (dt : 0 < δ) (d₀ : δ ≤ 1) (g : H ≤ 2*(M*M)) :
    WideChoice.tariff (9/4+δ) ((64*H)*(64*H)) (4096*N) *
      ((logFactor (4096*N):ℝ)+1) ≤
      70000000000000000 * full δ N H M d 0 := by
  have h : (4096:ℝ)^(5/4+δ) ≤ 4096^3 := by
    rw [←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    norm_num
    linarith
  have m := s.altitude dt g
  have z : (logFactor (4096*N):ℝ)+1 ≤ 117*L N^3 :=
    broad_log.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ (rich _) (by norm_num)) (by norm_num))
  have v : (N:ℝ)*H^2*M ≤ size N H M d 0 := main
  have r : 0 ≤ L N := by unfold L; positivity
  have l : 0 ≤ gain δ H := by unfold gain; positivity
  refine le_trans (mul_le_mul_of_nonneg_right (WideChoice.use_plain _ _ _) (by positivity)) ?_
  rw [wideTime,show 64*H*(64*H)=4096*(H*H) by ring,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_mul (4096:ℕ) N,Nat.cast_ofNat,
    show (9:ℝ)/4+δ-1 = 5/4+δ by ring,Real.mul_rpow (by norm_num) (by positivity)]
  calc
    _ ≤ 4096^3*((H:ℝ)^2*(2*M)*gain δ H)*(4096*(N:ℝ))*(117*L N^3) := by gcongr
    _ = (4096^4*2*117) * (L N^3 * gain δ H * ((N:ℝ)*H^2*M)) := by ring
    _ ≤ 70000000000000000 * (L N^3 * gain δ H * size N H M d 0) := by
      unfold size at *
      gcongr <;> norm_num
    _ = _ := rfl

end Shape

end NR15.Flag.StaticCost

