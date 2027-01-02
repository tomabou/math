import NR15.Flag.RatesQuota
import NR15.Flag.RatesStatic
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.StaticCost
open NR53 NR53.Repair.Actual.Middle.Veil
open Pinnacle.Express
open Pinnacle.Express.Ledger (L gain rich rich2 logarithm gain_one gain_lower)
open NR15 NR15.Root
variable {δ : ℝ} {n d p N H M a b t T k Q : ℕ}


variable {B K : ℕ}

namespace Shape
variable (s : Shape N H M)
include s

theorem scaled_exponent (dt : 0 < δ) (v : H ≤ B*B) (h : k ≤ 36*(H*H)) :
    ((k:ℝ)+1)^(5/4+δ) ≤ ((quot H B k:ℝ)+1)*(7*(H:ℝ))*gain δ H := by
  have x : (k:ℝ)+1 ≤ (6*(H:ℝ)+1)^2 := by
    have y : (k:ℝ) ≤ 36*((H:ℝ)*H) := by exact_mod_cast h
    nlinarith [Nat.cast_nonneg (α:=ℝ) H]
  have r : ((k:ℝ)+1)^δ ≤ gain δ H := by
    unfold gain
    rw [Real.rpow_mul (by positivity),Real.rpow_two]
    exact Real.rpow_le_rpow (by positivity) x dt.le
  have e : ((k:ℝ)+1)^(1/2:ℝ) ≤ 7*(H:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff.mpr ⟨by positivity,x⟩).trans (by linarith [s.plan.height])
  have a : ((k:ℝ)+1)^(1/4:ℝ) ≤ 7*(H:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by simp) (by norm_num : (1:ℝ)/4 ≤ 1/2)).trans e
  have b : ((k:ℝ)+1)^(1/4:ℝ) ≤ 7*(B:ℝ) := by
    rw [show (1:ℝ)/4 = 1/2*(1/2) by norm_num,Real.rpow_mul (by positivity),←Real.sqrt_eq_rpow]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,e.trans ?_⟩
    have w : (H:ℝ) ≤ (B:ℝ)*B := by exact_mod_cast v
    nlinarith [sq_nonneg (B:ℝ)]
  have c : (B:ℝ)*k ≤ (H:ℝ)*quot H B k := by exact_mod_cast quota (B:=B) (K:=k) s.large
  rw [Real.rpow_add (by positivity)]
  refine mul_le_mul ?_ r (by positivity) (by positivity)
  rw [show (5:ℝ)/4 = 1+1/4 by norm_num,Real.rpow_add (by positivity),Real.rpow_one]
  linarith only [a,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) k),c]

theorem scaled_power (dt : 0 < δ) (v : H ≤ B*B) (h : k ≤ 36*(H*H)) :
    (N:ℝ)*((k:ℝ)+1)^(5/4+δ) ≤ 14*full δ N H M (quot H B k) Q := by
  have g : (N:ℝ)*H ≤ size N H M (quot H B k) Q :=
    (mul_le_mul_of_nonneg_left s.plan.H_big (by positivity)).trans s.base
  have m : (N:ℝ)*H*((quot H B k:ℝ)+1) ≤ 2*size N H M (quot H B k) Q := by
    linarith only [g,event (N:=N) (H:=H) (M:=M) (k:=quot H B k) (Q:=Q)]
  have u : 0 ≤ gain δ H := zero_le_one.trans (gain_one dt _)
  calc
    _ ≤ (N:ℝ)*(((quot H B k:ℝ)+1) * (7*(H:ℝ)) * gain δ H) :=
      mul_le_mul_of_nonneg_left (s.scaled_exponent dt v h) (by positivity)
    _ = 7*(gain δ H * ((N:ℝ)*H*((quot H B k:ℝ)+1))) := by ring
    _ ≤ 7*(gain δ H * (2*size N H M (quot H B k) Q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m u) (by norm_num)
    _ = 14*(1 * gain δ H * size N H M (quot H B k) Q) := by ring
    _ ≤ 14*(L N * gain δ H * size N H M (quot H B k) Q) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (rich _) u) (by unfold size; positivity)) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (reduce dt) (by norm_num)

theorem trial_scaled (dt : 0 < δ) (v : H ≤ B*B) (h : k ≤ 36*(H*H)) :
    Pivot.fee δ N H M k ≤ allowance δ N H M (quot H B k) Q := by
  apply max_le ((s.bounds dt).budget.trans (ordinary dt))
  have g := s.baseline (k:=quot H B k) (Q:=Q) dt
  have y := s.scaled_power (Q:=Q) dt v h
  have h₀ : 0 ≤ coeff δ := zero_le_one.trans (NR53.Recovery.Mid.Fir.Fast.Rates.one_le dt)
  have m : (N:ℝ)*(((H*H:ℕ):ℝ)*(logFactor N:ℝ)^2 + ((k:ℝ)+1)^(5/4+δ)) ≤
      100 * full δ N H M (quot H B k) Q := by
    linarith only [g,y,full_nn (δ:=δ) (N:=N) (H:=H) (M:=M) (k:=quot H B k) (Q:=Q)]
  unfold NR53.Recovery.Mid.Fir.Fast.Rates.rate NR53.Recovery.Mid.Fir.Fast.Rates.bill
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m h₀) (by norm_num)).trans ?_
  unfold allowance cap full gain L size
  exact le_of_eq (by ring)

theorem press_packet (dt : 0 < δ) (g : k/M ≤ K) :
    Press.bill δ H (Pivot.size H M k) N ≤ 3000 * full δ N H M K Q := by
  unfold Press.bill
  rw [mul_assoc]
  have a := s.product (Q:=Q) (k:=K) dt (J:=Pivot.size H M k)
    (Nat.add_le_add_left g _)
  linarith only [a]

theorem thin_packet (dt : 0 < δ) (c : (4*a+14)*k ≤ H*K) :
    Thin.Ready.Price δ N H a M k ≤ 9 * full δ N H M K Q := by
  have g := s.tally (k:=K) (Q:=Q) dt
  have j := s.pay_N (k:=K) (Q:=Q) dt
  have y := s.plan.room
  have r := s.plan.N_one
  have w := (s.base (k:=K) (Q:=Q)).trans (expand dt)
  have p := (event (N:=N) (H:=H) (M:=M) (k:=K) (Q:=Q)).trans (expand dt)
  have v : (4*(a:ℝ)+14)*k ≤ (H:ℝ)*K := by exact_mod_cast c
  have z := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) N)
  unfold Thin.Ready.Price Thin.budget
  push_cast
  linarith only [g,j,y,r,w,p,z]

theorem pivot_packet (dt : 0 < δ) (c : (4*a+14)*k ≤ H*K) (g : k/M ≤ K) :
    Pivot.price δ N H a M Q k ≤ cap δ N H M K Q := by
  have u := s.bounds (k:=K) (Q:=Q) dt
  exact max_le (max_le u.tidy (allot (s.thin_packet dt c) (by norm_num)))
    (max_le u.slice (allot (s.press_packet dt g) (by norm_num)))

theorem pivot_scaled (dt : 0 < δ) (c : 4*a+14 ≤ B) (g : H ≤ B*M) :
    Pivot.price δ N H a M Q k ≤ cap δ N H M (quot H B k) Q :=
  s.pivot_packet dt (adjusted s.large c) (panel s.large g)

theorem allocations (dt : 0 < δ) :
    allowance δ N H M (quot H B k) (quot H B K) ≤
      3000000 * coeff δ * linear δ N H M B (k+K) := by
  have h : 0 ≤ coeff δ := zero_le_one.trans (NR53.Recovery.Mid.Fir.Fast.Rates.one_le dt)
  unfold allowance
  exact (mul_le_mul_of_nonneg_left s.quotients (by positivity : 0 ≤ 1000000 * coeff δ)).trans
    (le_of_eq (by ring))

end Shape
end NR15.Flag.StaticCost
