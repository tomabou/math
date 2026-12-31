import Rank2.Forest.TariffCap

/-! Pass from the rectangular products and one rate quote to
all the scalar, extraction, and internal-work inequalities. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Tariffs
open Stripe MM

variable {m n a b d w u H r i j k A L : ℕ} {α β x e ε η C D U c z : ℝ} {s : Bool}


theorem Band.range (h : Band s α β x e) (ha : a ≤ side (width m) x) :
    a ≤ width m := by
  simpa using ha.trans (side_mono (pos m) (h.narrow.trans h.large))

theorem Due.panels (p : Due m a r e η C) (he : 0 < η) (h : Band s α β x e)
    (ha : side (width m) α ≤ a) (hu : a ≤ side (width m) x) (hs : s = false) :
    (width m:ℝ)*side (width m) β*(width (cap m a):ℝ)^((1:ℝ)/4) ≤ (a:ℝ)*r := by
  have hm := positive m
  have hc := cap_quarter (h.range hu) ((side_lo ..).trans (Nat.cast_le.mpr ha))
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have hb := side_hi (pos m) (h.nonneg.trans h.narrow)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hb hm.le) hc
    (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ (p.pay (by linarith [p.ample] : (20:ℝ) ≤ C)
    (show 1+β+(1-α)*(1/4) ≤ e-1+η by linarith [h.anchor hs]))
  rw [Real.rpow_add hm,Real.rpow_add hm,Real.rpow_one]
  exact le_of_eq (by ring)

theorem Due.scans (p : Due m a r e η C) (he : 0 < η) (h : Band s α β x e)
    (ha : side (width m) α ≤ a) (hu : a ≤ side (width m) x) (hs : s = false) :
    (width m:ℝ)*(width (cap m a):ℝ)^((3:ℝ)/2) ≤ (a:ℝ)*r := by
  have hm := positive m
  have hc := cap_three (h.range hu) ((side_lo ..).trans (Nat.cast_le.mpr ha))
  refine (mul_le_mul_of_nonneg_left hc hm.le).trans ?_
  refine le_trans ?_ (p.pay p.ample
    (show 1+(1-α)*(3/2) ≤ e-1+η by linarith [h.decide hs]))
  rw [Real.rpow_add hm,Real.rpow_one,mul_left_comm]

theorem read_of_scan (ha : a ≤ width m) (hp : 0 < a)
    (hs : 8*width m*(8*b) ≤ a*r) : b*width (cap m a) ≤ r := by
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = b*(a*width (cap m a)) := by ring
    _ ≤ b*(10*width m) := Nat.mul_le_mul_left _ (cap_product ha)
    _ ≤ 8*width m*(8*b) := by ring_nf; omega
    _ ≤ _ := hs

theorem Due.epoch (p : Due m a r e η C) (h : Band s α β x e)
    (ha : side (width m) α ≤ a) (hu : a ≤ side (width m) x)
    (hd : 0 ≤ D) (hh : 2*D ≤ C)
    (hw : (u:ℝ) ≤ D*(width m:ℝ)^(e-1-x+β+η)) :
    u ≤ side (width m) β*r := by
  have hm := positive m
  have hp := range_positive ha
  have hx := (Nat.cast_le.mpr hu).trans (side_hi (pos m) h.nonneg)
  apply Nat.le_of_mul_le_mul_left _ hp
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  calc
    _ ≤ 2*(width m:ℝ)^x*(D*(width m:ℝ)^(e-1-x+β+η)) :=
      mul_le_mul hx hw (Nat.cast_nonneg _) (by positivity)
    _ = (width m:ℝ)^β*(2*D*(width m:ℝ)^(e-1+η)) := by
      rw [show e-1-x+β+η = β+(e-1+η)-x by ring]
      rw [Real.rpow_sub hm,Real.rpow_add hm β]
      field_simp
    _ ≤ (side (width m) β:ℝ)*((a:ℝ)*r) :=
      mul_le_mul (side_lo ..) (p.pay hh le_rfl) (by positivity) (by positivity)
    _ = _ := by ring

theorem complete (p : Due m a r e η C) (he : 0 < η) (h : Band s α β x e)
    (ha : side (width m) α ≤ a) (hu : a ≤ side (width m) x)
    (hc : Envelope (8*width m) (8*side (width m) β) (8*side (width m) x) w H)
    (hf : Envelope (8*width m) (8*width m) (8*side (width m) β) u H)
    (hw : w ≤ a*r) (hx : u ≤ side (width m) β*r) :
    Terms s m a (side (width m) β) (side (width m) x) w u H r := by
  have hp := range_positive ha
  have hm := h.range hu
  have hb := side_mono (pos m) h.large
  rw [side_one] at hb
  have ht := hc.outer.trans hw
  refine ⟨hp,hu,side_mono (pos m) h.narrow,hb,hc,hf,hw,hx,?_,?_,
    p.move he h hu hp,p.inner he h.half hm hp,read_of_scan hm hp ht,
    range_single h ha hu,p.panels he h ha hu,p.scans he h ha hu⟩
  · apply le_trans _ (hf.outer.trans hx)
    ring_nf
    omega
  · apply le_trans _ ht
    ring_nf
    omega

end Rank2.Forest.Tariffs

