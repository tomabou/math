import NR15.Flag.RatesTickets
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.StaticCost
open NR53 NR53.Repair.Actual.Middle.Veil
open Pinnacle.Express
open Pinnacle.Express.Ledger (L gain rich rich2 logarithm gain_one gain_lower)
open NR15 NR15.Root
variable {δ : ℝ} {n d p N H M a b t T k Q : ℕ}


variable {B : ℕ}
open NR53.Wedge.Spin.Deferred.Ledger.Pack
namespace Shape
variable (s : Shape N H M)
include s

theorem archived_labels (dt : 0 < δ) :
    area (8192*(H*H)) (128*N) * (logFactor (128*N):ℝ) * (logFactor (128*N):ℝ) ≤ 30000000 * full δ N H M 0 0 := by
  have u : 8192*((H:ℝ)*H)+1 ≤ 8193*(H:ℝ)^2 := by linarith [s.plan.height2]
  have w : 128*(N:ℝ)+1 ≤ 129*(N:ℝ) := by linarith [s.plan.N_one]
  have j : 0 ≤ L N := by unfold L; positivity
  have a : 0 ≤ Ledger.core N H 1 0 0 0 0 := by unfold Ledger.core Ledger.size L; positivity
  unfold area
  push_cast
  calc
    _ ≤ 8193*(H:ℝ)^2*(129*(N:ℝ))*(5*L N)*(5*L N) := by
      have y := tall_log (N:=N)
      gcongr
    _ = 26422425 * Ledger.core N H 1 0 0 0 0 := by
      unfold Ledger.core Ledger.size
      push_cast
      ring
    _ ≤ 30000000 * _ := mul_le_mul_of_nonneg_right (by norm_num) a
    _ ≤ _ := mul_le_mul_of_nonneg_left (s.covered dt) (by norm_num)


theorem archive_weight (dt : 0 < δ) (d₀ : δ ≤ 1) (g : H ≤ 2*(M*M)) :
    WideChoice.tariff (9/4+δ) (8192*(H*H)) (128*N) * (logFactor (128*N):ℝ) ≤
      1000000000000000 * full δ N H M 0 0 := by
  have h : (8192:ℝ)^(5/4+δ) ≤ 8192^3 := by
    rw [←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    norm_num
    linarith
  have m := s.altitude dt g
  have z : (logFactor (128*N):ℝ) ≤ 5*L N^3 :=
    tall_log.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ (rich _) (by norm_num)) (by norm_num))
  have v : (N:ℝ)*H^2*M ≤ size N H M 0 0 := main
  have r : 0 ≤ L N := by unfold L; positivity
  have l : 0 ≤ gain δ H := by unfold gain; positivity
  refine le_trans (mul_le_mul_of_nonneg_right (WideChoice.use_plain _ _ _) (by positivity)) ?_
  rw [wideTime,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul (128:ℕ),Nat.cast_ofNat,
    show (9:ℝ)/4+δ-1 = 5/4+δ by ring,Real.mul_rpow (by norm_num) (by positivity)]
  calc
    _ ≤ 8192^3*((H:ℝ)^2*(2*M)*gain δ H)*(128*(N:ℝ))*(5*L N^3) := by gcongr
    _ = 703687441776640 * (L N^3 * gain δ H * ((N:ℝ)*H^2*M)) := by ring
    _ ≤ 1000000000000000 * (L N^3 * gain δ H * size N H M 0 0) := by
      unfold size at *
      gcongr <;> norm_num
    _ = _ := rfl

theorem envelope_archive_any (dt : 0 < δ) (d₀ : δ ≤ 1) :
    Rank.archivePrice δ N H M * (logFactor (128*N):ℝ) ≤ envelope δ N H M B k := by
  by_cases small : 2*(M*M) ≤ H
  · exact s.envelope_archive dt small
  rw [Rank.archivePrice,ite_eq_right small,add_mul]
  have a := s.archived_labels dt
  have b := s.archive_weight dt d₀ (by omega)
  refine (add_le_add a b).trans ?_
  have e : 1000000000000000 + (30000000:ℝ) ≤ 300000000000000000*coeff δ := by
    linarith only [show 1 ≤ coeff δ from NR53.Recovery.Mid.Fir.Fast.Rates.one_le dt]
  refine le_trans ?_ (envelope_mono dt (N:=N) (H:=H) (M:=M) (B:=B) le_rfl le_rfl (Nat.zero_le k))
  rw [factor,←add_mul,add_comm]
  calc
    _ ≤ 300000000000000000*coeff δ * full δ N H M 0 0 :=
      mul_le_mul_of_nonneg_right e full_nn
    _ = _ := by unfold full gain L size coeff;push_cast;ring

theorem envelope_archive₁ (dt : 0 < δ) (d₀ : δ ≤ 1) :
    Rank.archivePrice δ N H M ≤ envelope δ N H M B k :=
  (le_mul_of_one_le_right (zero_le_one.trans (show (1:ℝ) ≤ Rank.archivePrice δ N H M from
      (area_budget 0 0).trans (Rank.little _ _ (Nat.zero_le _) (Nat.zero_le _))))
    (show 1 ≤ (logFactor (128*N):ℝ) by exact_mod_cast logFactor_pos _)).trans
    (s.envelope_archive_any dt d₀)

end Shape
end NR15.Flag.StaticCost
