import Rank2.Forest.UpperUniform

/-! Integer tariff arithmetic. Extract two elementary factors from
each fractional power, a rounded fourth root and a slack factor. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Finance
open Internal Space Meso Meso.Delay Code Run Circuit Loop
open scoped Classical

variable {m n p c u h d w b i k t v : ℕ} {η D : ℝ}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}


def root (k : ℕ) := MM.side k (1/4)

def loss (f : Rates) (m : ℕ) := Tariffs.loss f.η m

theorem width_pos (m : ℕ) : 0 < width m := by unfold width;omega

theorem width_le (m : ℕ) : m ≤ width m := Nat.le_add_left ..

theorem width_mono (ht : k ≤ m) : width k ≤ width m := Nat.add_le_add_left ht _

theorem side_mono (hη : 0 ≤ η) (ht : k ≤ m) : MM.side k η ≤ MM.side m η := by
  unfold MM.side
  apply Nat.ceil_mono
  gcongr

theorem side_mul (x : ℝ) (k m : ℕ) :
    MM.side (k*m) x ≤ MM.side k x * MM.side m x := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul (Stripe.side_lo ..) (Stripe.side_lo ..) (by positivity) (by positivity)

theorem root_mono (ht : k ≤ m) : root k ≤ root m := side_mono (by norm_num) ht

theorem root_small (hk : 0 < k) : root k ≤ k :=
  (Stripe.side_mono hk (show (1:ℝ)/4 ≤ 1 by norm_num)).trans (Stripe.side_one _).le

theorem root_pos (hk : 0 < k) : 0 < root k := Stripe.side_pos hk _

theorem root_mul (hk : 0 < k) (m : ℕ) : root (k*m) ≤ k*root m :=
  (side_mul _ _ _).trans (Nat.mul_le_mul_right _ (root_small hk))

theorem log_loss (f : Rates) (m : ℕ) : Tariffs.logFactor m ≤ loss f m :=
  Nat.le_add_right ..

theorem loss_pos (f : Rates) (m : ℕ) : 0 < loss f m :=
  (Nat.succ_pos _).trans_le (log_loss f m)

theorem slack (f : Rates) (m : ℕ) : MM.side (width m) f.η ≤ loss f m := Nat.le_add_left ..

theorem bulk (f : Rates) (k : ℕ) (ht : t ≤ k*width m) :
    MM.side t f.η ≤ MM.side k f.η*loss f m :=
  (side_mono f.positive.le ht).trans ((side_mul ..).trans (Nat.mul_le_mul_left _ (slack ..)))

theorem quarter (hn : 0 < n) :
    (n:ℝ)^(1/4+η) ≤ (root n:ℝ)*MM.side n η := by
  rw [Real.rpow_add (by positivity)]
  exact mul_le_mul (Stripe.side_lo ..) (Stripe.side_lo ..) (by positivity) (by positivity)

theorem five (hn : 0 < n) :
    (n:ℝ)^(5/4+η) ≤ (n:ℝ) * (root n* (MM.side n η:ℝ)) := by
  rw [show 5/4+η = 1+(1/4+η) by ring,Real.rpow_add (by positivity),Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (quarter hn) (by positivity)

theorem nine (hn : 0 < n) :
    (n:ℝ)^(9/4+η) ≤ (n:ℝ) * (n * (root n*(MM.side n η:ℝ))) := by
  rw [show 9/4+η = 1+(5/4+η) by ring,Real.rpow_add (by positivity),Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (five hn) (by positivity)

theorem half (hn : 0 < n) :
    (n:ℝ)^(5/2+η) ≤ (n:ℝ)*(n*(root n*(root n*(MM.side n η:ℝ)))) := by
  rw [show 5/2+η = 1+(1/4+(5/4+η)) by ring,Real.rpow_add (by positivity),Real.rpow_one]
  rw [Real.rpow_add (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ (root n:ℝ) * (n*(root n*(MM.side n η:ℝ))) :=
      mul_le_mul (Stripe.side_lo ..) (five hn) (by positivity) (by positivity)
    _ = _ := by ring


end Rank2.Forest.Epoch.Finance

