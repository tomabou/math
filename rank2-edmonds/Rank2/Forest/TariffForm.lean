import Rank2.Forest.Tariffs

/-! Common real parameter form of the three rectangular schedules.
The pass rate is rounded only after division by the actual gap. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Tariffs
open Stripe MM

variable {m n a b d w u H r i j k A L : ℕ} {α β x e ε η C D U c z : ℝ} {s : Bool}


structure Band (s : Bool) (α β x e : ℝ) : Prop extends Stripe.Band β x e where
  half : 5/2 ≤ e
  single : s = true → x = 0
  anchor : s = false → 2+β+(1-α)/4 ≤ e
  decide : s = false → 2+3*(1-α)/2 ≤ e

theorem low : Band true 0 (1/2) 0 (5/2) :=
  ⟨Stripe.small,le_rfl,fun _ => rfl,nofun,nofun⟩

theorem mid (h : MiddleBand α β x) : Band false α β x (599/200) :=
  ⟨h.toBand,by norm_num,nofun,fun _ => h.anchors,fun _ => h.internal⟩

theorem pos (m : ℕ) : 0 < width m := by unfold width;omega

theorem positive (m : ℕ) : (0:ℝ) < width m := by exact_mod_cast pos m

theorem one (m : ℕ) : (1:ℝ) ≤ width m := by exact_mod_cast pos m

theorem power (m : ℕ) (h : x ≤ z) : (width m:ℝ)^x ≤ (width m:ℝ)^z :=
  Real.rpow_le_rpow_of_exponent_le (one m) h

theorem above (m : ℕ) (h : 0 ≤ x) : 1 ≤ (width m:ℝ)^x :=
  Real.one_le_rpow (one m) h

theorem range_positive (ha : side (width m) α ≤ a) : 0 < a :=
  (side_pos (pos m) α).trans_le ha

theorem range_single (h : Band s α β x e) (ha : side (width m) α ≤ a)
    (ha' : a ≤ side (width m) x) (hs : s = true) : a = 1 := by
  have hu := range_positive ha
  rw [h.single hs] at ha'
  simpa [side] using Nat.le_antisymm ha' (show side (width m) 0 ≤ a by simpa [side])

structure Due (m a r : ℕ) (e η C : ℝ) : Prop where
  ample : 100 ≤ C
  lower : C*(width m:ℝ)^(e-1+η) ≤ (a:ℝ)*r
  upper : (a:ℝ)*r ≤ 2*C*(width m:ℝ)^(e-1+η)

theorem ceiling (h : Band s α β x e) (he : 0 < η) (hc : 100 ≤ C)
    (ha : side (width m) α ≤ a) (ha' : a ≤ side (width m) x) :
    ∃ r, Due m a r e η C := by
  have hp : (0:ℝ) < a := by exact_mod_cast range_positive ha
  have hm := positive m
  have hw := h.shift
  have hn := Real.rpow_nonneg hm.le (e-1+η)
  have hA : (a:ℝ) ≤ C*(width m:ℝ)^(e-1+η) := by
    refine (Nat.cast_le.mpr ha').trans <| (side_hi (pos m) h.nonneg).trans ?_
    exact mul_le_mul (by linarith) (power m (by linarith)) (by positivity) (by linarith)
  let v := C*(width m:ℝ)^(e-1+η)
  refine ⟨⌈v/(a:ℝ)⌉₊,hc,?_,?_⟩
  · rw [mul_comm (a:ℝ)]
    exact (div_le_iff₀ hp).mp (Nat.le_ceil _)
  · have hv : 0 ≤ v := by unfold v;exact mul_nonneg (by linarith) hn
    have hl := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
      (show 0 ≤ v/(a:ℝ) by positivity)).le hp.le
    rw [mul_add,mul_div_cancel₀ _ hp.ne',mul_one] at hl
    unfold v at *
    linarith

theorem Due.pay (p : Due m a r e η C) (hc : c ≤ C) (hz : z ≤ e-1+η) :
    c*(width m:ℝ)^z ≤ (a:ℝ)*r :=
  (mul_le_mul hc (power m hz) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (by linarith [p.ample])).trans p.lower

end Rank2.Forest.Tariffs

