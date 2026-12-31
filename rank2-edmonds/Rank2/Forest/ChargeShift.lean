import Rank2.Forest.ChargeFetch

/-! Thin products, including those wider than the ambient
dimension after a burst of completed repairs. A fourth root and
the slack power can each absorb one additional logarithm. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Finance
open Internal Space Meso Meso.Delay Code Run Circuit Loop
open scoped Classical

variable {m n p c u h d w b i k t v : ℕ} {η D : ℝ}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}


theorem slack_linear (he : f.η ≤ 1) (hk : 0 < k) : MM.side k f.η ≤ k :=
  (Stripe.side_mono hk he).trans (Stripe.side_one _).le

theorem broad (he : f.η ≤ 1) (hb : 0 < b)
    (ht : t ≤ b*loss f m*width m) :
    MM.side t f.η ≤ b*loss f m*loss f m :=
  (bulk f _ ht).trans (Nat.mul_le_mul_right _
    (slack_linear he (Nat.mul_pos hb (loss_pos ..))))

def thinCoeff (D : ℝ) (b : ℕ) := 2*⌈D⌉₊*b*b

theorem thin (j : Design m n p) (D : ℝ) (he : f.η ≤ 1) (hb : 0 < b)
    (ht : width t ≤ b*loss f m*width m) :
    ⌈D*(width m:ℝ)*(width t:ℝ)^(5/4+f.η)⌉₊ ≤
      fee f m (thinCoeff D b) (width t*j.rate) := by
  have hr := (root_mono ht).trans (root_mul (Nat.mul_pos hb (loss_pos ..)) _)
  have hx := broad he hb ht
  have hq :
      ⌈D*(width m:ℝ)*(width t:ℝ)^(5/4+f.η)⌉₊ ≤
      ⌈D⌉₊*width m*(width t*(root (width t)*MM.side (width t) f.η)) := by
    apply Nat.ceil_le.mpr
    push_cast
    exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
      (five (width_pos _)) (by positivity) (by positivity)
  calc
    _ ≤ ⌈D⌉₊*width m*(width t*((b*loss f m*root (width m))*(b*loss f m*loss f m))) :=
      hq.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hr hx)))
    _ = ⌈D⌉₊*b*b*loss f m^3*(width t*(width m*root (width m))) := by ring
    _ ≤ ⌈D⌉₊*b*b*loss f m^4*(width t*(2*j.rate)) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (pad f m (by decide : 3 ≤ 4)))
        (Nat.mul_le_mul_left _ (fifth_rate j))
    _ = _ := by unfold fee thinCoeff;ring

theorem shift_product (f : Rates) (j : Design m n p)
    (he : f.η ≤ 1) (ht : t ≤ m) :
    Delay.shiftW f.slow f.η f.c j.step j.w m t ≤
      fee f m (f.c+thinCoeff f.slow 1) ((j.gap+t)*j.rate) := by
  have hw := (width_mono ht).trans (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (by decide : 0 < 1) (loss_pos f m)))
  refine plus (lower f m (fetch f j t)) (reduce (thin j f.slow he (by decide : 0 < 1) hw) ?_)
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right j.terms.pos _)

theorem carry (j : Design m n p) (hi : i ≤ j.block) (t : ℕ) :
    1+Departure.carryW m i t ≤ 800*((j.gap+t)*j.rate) := by
  have hb : width (i+t) ≤ 2*j.block+t := by have := j.pos;unfold width;omega
  have hw : width t ≤ 2*j.block+t := by have := j.pos;unfold width;omega
  have ha : 0 < width m*(2*j.block+t) := Nat.mul_pos (width_pos _) (by have := j.pos;omega)
  calc
    _ ≤ width m*(2*j.block+t) + (200*width m*(2*j.block+t) +
        (80*width m*(2*j.block+t)+80*width m*(2*j.block+t))) := by
      unfold Departure.carryW
      gcongr
      exact ha
    _ = 361*(2*(width m*j.block)+t*width m) := by ring
    _ ≤ 361*(2*(j.gap*j.rate)+t*j.rate) := by
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ j.terms.scan)
        (Nat.mul_le_mul_left _ (base j)))
    _ ≤ _ := by rw [add_mul]; omega

def shiftCoeff (f : Rates) := f.c+thinCoeff f.slow 1+800

theorem shift (f : Rates) (j : Design m n p) (he : f.η ≤ 1)
    (hi : i ≤ j.block) (ht : t ≤ m) :
    Departure.shiftW f j i t ≤ fee f m (shiftCoeff f) ((j.gap+t)*j.rate) :=
  plus (shift_product f j he ht) (lower f m (carry j hi t))

end Rank2.Forest.Epoch.Finance

