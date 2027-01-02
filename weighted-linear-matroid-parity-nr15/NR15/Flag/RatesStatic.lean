import NR15.Flag.RatesShift
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.StaticCost
open NR53 NR53.Repair.Actual.Middle.Veil
open Pinnacle.Express
open Pinnacle.Express.Ledger (L gain rich rich2 logarithm gain_one gain_lower)
open NR15 NR15.Root
variable {δ : ℝ} {n d p N H M a b t T k Q : ℕ}


structure Bounds (δ : ℝ) (N H M k Q : ℕ) : Prop where
  one : 1 ≤ cap δ N H M k Q
  width : (N:ℝ) ≤ cap δ N H M k Q
  setup : Refit.setup N H ≤ cap δ N H M k Q
  bill : Refit.bill δ N H M ≤ cap δ N H M k Q
  price : ∀ {m}, m ≤ 4*M → Refit.price δ N H m ≤ cap δ N H M k Q
  expense : Refit.expense δ N H M ≤ cap δ N H M k Q
  rail : Rail.charge δ N H M ≤ cap δ N H M k Q
  «macro» : Macro.charge δ N H M Q ≤ cap δ N H M k Q
  migrate : Macro.Migrate.cost N H ≤ cap δ N H M k Q
  tidy : Tidy.bill δ N H M Q ≤ cap δ N H M k Q
  thin : ∀ {a}, 4*a+14 ≤ H → Thin.Ready.Price δ N H a M k ≤ cap δ N H M k Q
  road : Slice.price δ N H M ≤ cap δ N H M k Q
  budget : Pivot.budget δ N H M ≤ cap δ N H M k Q
  pivot : ∀ {a}, 4*a+14 ≤ H → Pivot.price δ N H a M Q k ≤ cap δ N H M k Q
  perch : ∀ {m}, m ≤ 4*M → Perch.budget δ N H m ≤ cap δ N H M k Q
  tally : Slice.tally δ N H (2*H*M) ≤ cap δ N H M k Q
  press : Press.bill δ H (Pivot.size H M k) N ≤ cap δ N H M k Q
  hull : Hull.price δ N H Q ≤ cap δ N H M k Q
  load : Release.time N H ≤ cap δ N H M k Q
  slice : (N:ℝ)+((H*H:ℕ):ℝ)*Slice.rate N ≤ cap δ N H M k Q

theorem Shape.bounds (s : Shape N H M) (dt : 0 < δ) : Bounds δ N H M k Q := by
  refine ⟨s.enough dt,allot (C:=1) (by rw [one_mul];exact s.pay_N dt) (by norm_num),
    allot (s.setup dt) (by norm_num),allot (s.bill dt) (by norm_num),
    fun h => allot (s.price dt h) (by norm_num),allot (s.expense dt) (by norm_num),
    allot (s.rail dt) (by norm_num),allot (s.station dt) (by norm_num),
    allot (s.migrate dt) (by norm_num),allot (s.tidy dt) (by norm_num),
    fun h => allot (s.thin dt h) (by norm_num),allot (s.road dt) (by norm_num),
    allot (s.budget dt) (by norm_num),fun h => allot (s.pivot dt h) (by norm_num),
    fun h => allot (s.perch dt h) (by norm_num),allot (s.tally dt) (by norm_num),
    allot (s.press dt) (by norm_num),allot (s.hull dt) (by norm_num),
    allot (s.release dt) (by norm_num),allot (s.read dt) (by norm_num)⟩

abbrev coeff := NR53.Recovery.Mid.Fir.Fast.Rates.coefficient
def allowance (δ : ℝ) (N H M k Q : ℕ) := 1000000 * coeff δ * cap δ N H M k Q

theorem ordinary (dt : 0 < δ) : cap δ N H M k Q ≤ allowance δ N H M k Q :=
  le_mul_of_one_le_left (by unfold cap; positivity)
    (one_le_mul_of_one_le_of_one_le (by norm_num) (NR53.Recovery.Mid.Fir.Fast.Rates.one_le dt))

namespace Shape
variable (s : Shape N H M)
include s

theorem exponent (dt : 0 < δ) (h : k ≤ 36*(H*H)) :
    ((k:ℝ)+1)^(5/4+δ) ≤ ((k:ℝ)+1) * (7*(H:ℝ)) * gain δ H := by
  have x : (k:ℝ)+1 ≤ (6*(H:ℝ)+1)^2 := by
    have y : (k:ℝ) ≤ 36*((H:ℝ)*H) := by exact_mod_cast h
    nlinarith [Nat.cast_nonneg (α:=ℝ) H]
  have r : ((k:ℝ)+1)^δ ≤ gain δ H := by
    unfold gain
    rw [Real.rpow_mul (by positivity),Real.rpow_two]
    exact Real.rpow_le_rpow (by positivity) x dt.le
  have a : ((k:ℝ)+1)^(1/4:ℝ) ≤ 7*(H:ℝ) := by
    calc
      _ ≤ ((k:ℝ)+1)^(1/2:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by simp) (by norm_num)
      _ ≤ 6*(H:ℝ)+1 := by
        rw [←Real.sqrt_eq_rpow]
        exact Real.sqrt_le_iff.mpr ⟨by positivity,x⟩
      _ ≤ _ := by linarith [s.plan.height]
  rw [Real.rpow_add (by positivity)]
  refine mul_le_mul ?_ r (by positivity) (by positivity)
  rw [show (5:ℝ)/4 = 1+1/4 by norm_num,Real.rpow_add (by positivity),Real.rpow_one]
  exact mul_le_mul_of_nonneg_left a (by positivity)

theorem power (dt : 0 < δ) (h : k ≤ 36*(H*H)) :
    (N:ℝ)*((k:ℝ)+1)^(5/4+δ) ≤ 14*full δ N H M k Q := by
  have g : (N:ℝ)*H ≤ size N H M k Q :=
    (mul_le_mul_of_nonneg_left s.plan.H_big (by positivity)).trans s.base
  have m : (N:ℝ)*H*((k:ℝ)+1) ≤ 2*size N H M k Q := by
    linarith only [g,event (N:=N) (H:=H) (M:=M) (k:=k) (Q:=Q)]
  have u : 0 ≤ gain δ H := zero_le_one.trans (gain_one dt _)
  calc
    _ ≤ (N:ℝ)*(((k:ℝ)+1) * (7*(H:ℝ)) * gain δ H) :=
      mul_le_mul_of_nonneg_left (s.exponent dt h) (by positivity)
    _ = 7*(gain δ H * ((N:ℝ)*H*((k:ℝ)+1))) := by ring
    _ ≤ 7*(gain δ H * (2*size N H M k Q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m u) (by norm_num)
    _ = 14*(1 * gain δ H * size N H M k Q) := by ring
    _ ≤ 14*(L N * gain δ H * size N H M k Q) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (rich _) u) (by unfold size; positivity)) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (reduce dt) (by norm_num)

theorem baseline (dt : 0 < δ) :
    (N:ℝ)*(((H*H:ℕ):ℝ)*(logFactor N:ℝ)^2) ≤ full δ N H M k Q := by
  have u : (logFactor N:ℝ) ≤ L N := le_trans (by simp) (logarithm (m:=N) (by omega))
  refine le_trans ?_ (s.covered dt)
  unfold Ledger.core Ledger.size
  push_cast
  calc
    _ ≤ (N:ℝ)*((H*H:ℝ)*L N^2) := by gcongr
    _ = _ := by ring

theorem trial (dt : 0 < δ) (h : k ≤ 36*(H*H)) :
    Pivot.fee δ N H M k ≤ allowance δ N H M k Q := by
  apply max_le ((s.bounds dt).budget.trans (ordinary dt))
  have g := s.baseline (k:=k) (Q:=Q) dt
  have y := s.power (Q:=Q) dt h
  have h₀ : 0 ≤ coeff δ := zero_le_one.trans (NR53.Recovery.Mid.Fir.Fast.Rates.one_le dt)
  have m : (N:ℝ)*(((H*H:ℕ):ℝ)*(logFactor N:ℝ)^2 + ((k:ℝ)+1)^(5/4+δ)) ≤
      100 * full δ N H M k Q := by
    linarith only [g,y,full_nn (δ:=δ) (N:=N) (H:=H) (M:=M) (k:=k) (Q:=Q)]
  unfold NR53.Recovery.Mid.Fir.Fast.Rates.rate NR53.Recovery.Mid.Fir.Fast.Rates.bill
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m h₀) (by norm_num)).trans ?_
  unfold allowance cap full gain L size
  exact le_of_eq (by ring)

end Shape
end NR15.Flag.StaticCost
