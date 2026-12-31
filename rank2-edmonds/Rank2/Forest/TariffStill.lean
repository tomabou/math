import Rank2.Forest.TariffLoss

/-! The one-shot portion of a stationary solve pays for the
final exhaustive scan and the last materialization. Every
further term is proportional to the actual drop. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Tariffs
open Stripe MM

variable {m n a b d w u H r i j k A L : ℕ} {α β x e ε η C D U c z : ℝ} {s : Bool}


theorem Due.unit (p : Due m 1 r (5/2) η C) :
    (r:ℝ) ≤ 2*C*(width m:ℝ)^(3/2+η) := by
  simpa only [Nat.cast_one,one_mul,show (5:ℝ)/2-1 = 3/2 by norm_num] using p.upper

theorem Due.static (p : Due m 1 r (5/2) η C) (he : 0 < η) :
    (start m:ℝ) + (side (width m) (1/2):ℝ)*r ≤
      8*C*(width m:ℝ)^(9/4+η) := by
  have hm := positive m
  have hc : 100 ≤ C := p.ample
  have hc' : 0 < C := by linarith
  have hu : (start m:ℝ) ≤ 2*(width m:ℝ)^((9:ℝ)/4) :=
    side_hi (pos m) (by norm_num)
  have hx := side_hi (pos m) (by norm_num : (0:ℝ) ≤ 1/2)
  have hb : (side (width m) (1/2):ℝ)*r ≤ 4*C*(width m:ℝ)^(9/4+η) := by
    refine (mul_le_mul hx p.unit (by positivity) (by positivity)).trans ?_
    calc
      _ = 4*C*(width m:ℝ)^(1/2+(3/2+η)) := by
        rw [Real.rpow_add hm (1/2) (3/2+η)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (power m (by linarith)) (by positivity)
  have hv : (start m:ℝ) ≤ 4*C*(width m:ℝ)^(9/4+η) :=
    hu.trans (mul_le_mul (by linarith) (power m (by linarith)) (by positivity) (by positivity))
  exact (add_le_add hv hb).trans_eq (by ring)

theorem Mild.scale (h : Mild η D A) (he : 10*η ≤ ε) (hd : 0 < D)
    (hc : 0 ≤ C) (hx : U ≤ 8*C*(width m:ℝ)^(z+η)) (hu : 0 ≤ U) :
    (A:ℝ)*(loss η m:ℝ)^8*U ≤ 8*D*C*(width m:ℝ)^(z+ε) := by
  have hm := positive m
  refine (mul_le_mul (h.eight m) hx hu (by positivity)).trans ?_
  calc
    _ = 8*D*C*(width m:ℝ)^(9*η+(z+η)) := by
      rw [Real.rpow_add hm (9*η)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (power m (by linarith)) (by positivity)

theorem Due.still (p : Due m 1 r (5/2) η C) (hp : 0 < η)
    (he : 10*η ≤ ε) (hd : 0 < D) (h : Mild η D A) (k : ℕ) :
    (Tariffs.still A η m (side (width m) (1/2)) r k:ℝ) ≤
      8*D*C*((width m:ℝ)^(9/4+ε)+(width m:ℝ)^(3/2+ε)*k) := by
  have hc : 0 ≤ C := by linarith [p.ample]
  have ht := h.scale he hd hc (p.static hp) (by positivity)
  have hr := h.scale he hd hc (p.unit.trans
    (by gcongr;norm_num : 2*C*(width m:ℝ)^(3/2+η) ≤ 8*C*(width m:ℝ)^(3/2+η)))
    (Nat.cast_nonneg _)
  unfold Tariffs.still
  push_cast
  rw [mul_add,mul_add (8*D*C)]
  refine add_le_add ht ?_
  rw [mul_comm (k:ℝ),← mul_assoc,← mul_assoc (8*D*C)]
  exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)

end Rank2.Forest.Tariffs

