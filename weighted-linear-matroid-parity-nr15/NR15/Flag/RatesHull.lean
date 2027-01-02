import NR15.Flag.RatesCap
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

open Matrix Finset Front Branched NR53.Repair.Actual.Forest Observed
open NR15 NR15.Root NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {n d p N H R h t T b k Q₁ Q₂ W : ℕ}


namespace Ledger
theorem share {Q : ℕ} (q : Q ≤ Q₁ + Q₂) :
    (N:ℝ)*H*Q ≤ size N H R b k Q₁ Q₂ := by
  have z : (Q:ℝ) ≤ Q₁ + (Q₂:ℝ) := by exact_mod_cast q
  exact (mul_le_mul_of_nonneg_left z (by positivity)).trans
    (le_add_of_nonneg_left (by positivity))

theorem show_full {A B : ℝ} (dt : 0 < δ) (h : A ≤ B*full δ N H R b k Q₁ Q₂)
    (p : B ≤ 100000000000) : A ≤ tax δ N H R b k Q₁ Q₂ :=
  full_cost dt <| h.trans <| mul_le_mul_of_nonneg_right p
    (by unfold full size L gain; positivity)

namespace Plan
variable (a : Plan n d N H R T b W)
include a

theorem hull {Q : ℕ} (dt : 0 < δ) (q : Q ≤ Q₁ + Q₂) :
    Hull.price δ N (6*H) Q ≤ tax δ N H R b k Q₁ Q₂ := by
  have u := logarithm (N:=N) (m:=N) (by omega)
  have g := gain_lower dt H (x:=6*H) le_rfl
  push_cast at g
  have m : (N:ℝ)*(6*H*(6*H)+6*H*Q) ≤ 42*size N H R b k Q₁ Q₂ := by
    linarith only [a.H_size (k:=k) (Q₁:=Q₁) (Q₂:=Q₂),share (N:=N) (H:=H) (R:=R) (b:=b) (k:=k) q]
  apply show_full dt (B:=4200000) _ (by norm_num)
  unfold Hull.price Spur.price Spur.adjust Spur.amount
  push_cast
  calc
    _ ≤ L N * (gain δ H * (100000*(N:ℝ)*(6*H*(6*H)+6*H*Q)*L N^2)) := by
      have hu : 0 ≤ L N := zero_le_one.trans (rich _)
      have hg : 0 ≤ gain δ H := zero_le_one.trans (gain_one dt _)
      gcongr
    _ = 100000 * (L N^3*gain δ H) * ((N:ℝ)*(6*H*(6*H)+6*H*Q)) := by ring
    _ ≤ 100000 * (L N^3*gain δ H) * (42*size N H R b k Q₁ Q₂) :=
        mul_le_mul_of_nonneg_left m (by unfold L gain; positivity)
    _ = _ := by unfold full; ring

theorem perch (dt : 0 < δ) :
    Perch.budget δ N H (4*R) ≤ 400000*full δ N H R b k Q₁ Q₂ := by
  have u := logarithm (N:=N) (m:=N) (by omega)
  have g := gain_lower dt H (x:=H) (by omega)
  push_cast at g
  have m : (N:ℝ)*H^2*R ≤ size N H R b k Q₁ Q₂ :=
    (mul_le_mul_of_nonneg_left a.R_big (by positivity)).trans root_le
  unfold Perch.budget Spur.price Spur.adjust Spur.amount
  push_cast
  simp only [mul_zero,add_zero]
  calc
    _ ≤ 4*(R:ℝ) * (gain δ H * (100000*(N:ℝ)*(H*H)*L N^2)) := by
      have hg : 0 ≤ gain δ H := zero_le_one.trans (gain_one dt _)
      gcongr
    _ = 400000 * (L N^2 * gain δ H * ((N:ℝ)*H^2*R)) := by ring
    _ ≤ _ := by
      unfold full
      have hg : 0 ≤ gain δ H := zero_le_one.trans (gain_one dt _)
      have hu := rich N
      gcongr
      all_goals first | exact m | norm_num | exact hu

theorem altitude (dt : 0 < δ) (h : H ≤ 2*(R*R)) :
    ((H*H:ℕ):ℝ)^(5/4+δ) ≤ (H:ℝ)^2*(2*R^2) * gain δ H := by
  have l : (H:ℝ) ≤ 2*(R:ℝ)^2 := by rw [sq];exact_mod_cast h
  have e := gain_lower dt H (x:=H) (by omega)
  have y : (1:ℝ) ≤ ((H*H:ℕ):ℝ) := by push_cast; nlinarith [a.height2]
  rw [Real.rpow_add (by linarith)]
  refine mul_le_mul ?_ e (by positivity) (by positivity)
  calc
    _ ≤ ((H*H:ℕ):ℝ)^(3/2:ℝ) := Real.rpow_le_rpow_of_exponent_le y (by norm_num)
    _ = (H:ℝ)^3 := by
      rw [Nat.cast_mul,←sq,←Real.rpow_natCast_mul (by positivity)]
      norm_num
    _ ≤ _ := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left l (by positivity)

theorem extra (dt : 0 < δ) :
    Tilt.allowance δ N H R ≤ 7648 * full δ N H R b k Q₁ Q₂ := by
  unfold Tilt.allowance
  split
  · unfold full L size gain
    positivity
  next o =>
    have m := a.altitude dt (by omega)
    have w : (logFactor N:ℝ)^2 ≤ L N^3 :=
      (pow_le_pow_left₀ (by positivity)
        (le_trans (by simp) (logarithm (N:=N) (m:=N) (by omega))) 2).trans
        (pow_le_pow_right₀ (rich _) (by decide))
    unfold Tilt.extra Rounds.pageRate
    calc
     _ ≤ 3824*(((H:ℝ)^2*(2*R^2)*gain δ H)*N*L N^3) := by
       have hu : 0 ≤ L N := zero_le_one.trans (rich _)
       have hg : 0 ≤ gain δ H := zero_le_one.trans (gain_one dt _)
       gcongr
     _ = 7648 * (L N^3 * gain δ H * ((N:ℝ)*H^2*R^2)) := by ring
     _ ≤ _ := mul_le_mul_of_nonneg_left
       (mul_le_mul_of_nonneg_left root_le (by unfold gain L; positivity)) (by norm_num)

theorem expense (dt : 0 < δ) :
    Refit.expense δ N H R ≤ tax δ N H R b k Q₁ Q₂ := by
  unfold Refit.expense Refit.bill Refit.price
  have c : Release.time N H ≤ 300000*full δ N H R b k Q₁ Q₂ :=
    a.charge.trans (mul_le_mul_of_nonneg_left (full_core dt) (by norm_num))
  have s : Refit.setup N H ≤ 8*full δ N H R b k Q₁ Q₂ :=
    a.provision.trans (mul_le_mul_of_nonneg_left (full_core dt) (by norm_num))
  apply show_full dt (B:=707656) _ (by norm_num)
  linarith only [c,s,a.extra (k:=k) (Q₁:=Q₁) (Q₂:=Q₂) dt,a.perch (k:=k) (Q₁:=Q₁) (Q₂:=Q₂) dt]
end Plan
end Ledger
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
