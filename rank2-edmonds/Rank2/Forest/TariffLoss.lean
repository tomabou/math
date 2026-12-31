import Rank2.Forest.TariffSupply
import Rank2.Assembly.Polylog

/-! One common slack absorbs the logarithms and all rectangular
overheads. The ninth factor covers the logarithm in the initial
potential. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Tariffs
open Stripe MM

variable {m n a b d w u H r i j k A L : ℕ} {α β x e ε η C D U c z : ℝ} {s : Bool}


def Mild (η B : ℝ) (A : ℕ) :=
  ∀ m : ℕ, (A:ℝ)*(loss η m:ℝ)^9 ≤ B*(width m:ℝ)^(9*η)

theorem losses (he : 0 < η) : ∃ D : ℝ, 0 < D ∧
    ∀ m : ℕ, (loss η m:ℝ) ≤ D*(width m:ℝ)^η := by
  obtain ⟨D,hD,h⟩ := Assembly.logarithmic he
  refine ⟨D+3,by positivity,fun m => ?_⟩
  have ht := h _ (pos m)
  have hx := side_hi (pos m) he.le
  have hu := above m he.le
  change ((Extension.logarithm (width m)+1+side (width m) η:ℕ):ℝ) ≤ _
  push_cast
  linarith

theorem mild (he : 0 < η) (A : ℕ) : ∃ B : ℝ, 0 < B ∧ Mild η B A := by
  obtain ⟨D,hD,h⟩ := losses he
  let B := (A+1:ℝ)*D^9
  refine ⟨B,by unfold B;positivity,fun m => ?_⟩
  have hm := positive m
  refine (mul_le_mul (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    (pow_le_pow_left₀ (by positivity) (h m) 9) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast hm.le]
  unfold B
  push_cast
  rw [mul_comm η,mul_assoc]

theorem slack (he : 0 < ε) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 10*η ≤ ε :=
  ⟨min 1 (ε/10),by positivity,min_le_left ..,
    by linarith [min_le_right (1:ℝ) (ε/10)]⟩

theorem factor (η : ℝ) (m : ℕ) : logFactor m ≤ loss η m := Nat.le_add_right ..

theorem loss_pos (η : ℝ) (m : ℕ) : 0 < loss η m :=
  (Nat.succ_pos _).trans_le (factor η m)

theorem Mild.eight (h : Mild η D A) (m : ℕ) :
    (A:ℝ)*(loss η m:ℝ)^8 ≤ D*(width m:ℝ)^(9*η) :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast loss_pos η m :
    (1:ℝ) ≤ loss η m) (by decide : 8 ≤ 9)) (Nat.cast_nonneg _)).trans (h m)

theorem lead (η : ℝ) (A m r a : ℕ) :
    (phase A η m r:ℝ)*a ≤
      (A:ℝ)*(loss η m:ℝ)^9*((width m:ℝ)*((a:ℝ)*r)) := by
  have h : (logFactor m:ℝ) ≤ loss η m := by exact_mod_cast factor η m
  unfold phase
  push_cast
  calc
    _ ≤ (A:ℝ)*(loss η m:ℝ)^8*width m*loss η m*r*a := by gcongr
    _ = _ := by ring

theorem Due.phase (p : Due m a r e η C) (he : 10*η ≤ ε) (hd : 0 < D)
    (h : Mild η D A) :
    (Tariffs.phase A η m r:ℝ)*a ≤ 8*D*C*(width m:ℝ)^(e+ε) := by
  have hm := positive m
  have hc := p.ample
  have hc' : 0 < C := by linarith
  refine (lead η A m r a).trans ?_
  calc
    _ ≤ D*(width m:ℝ)^(9*η)*((width m:ℝ)*(2*C*(width m:ℝ)^(e-1+η))) :=
      mul_le_mul (h m) (mul_le_mul_of_nonneg_left p.upper hm.le) (by positivity) (by positivity)
    _ = 2*D*C*(width m:ℝ)^(9*η+(1+(e-1+η))) := by
      rw [Real.rpow_add hm (9*η),Real.rpow_add hm 1,Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul (by gcongr; norm_num) (power m (by linarith))
      (by positivity) (by positivity)

end Rank2.Forest.Tariffs

