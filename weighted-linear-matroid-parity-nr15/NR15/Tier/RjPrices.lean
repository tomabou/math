import NR15.Tier.RiLaunch
import NR15.Tier.QzPaid
import NR53.Charge
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast.Rates
open Upper Segments
variable {δ : ℝ} {N n R r k v j u D bands m b a : ℕ}


def coefficient (δ : ℝ) : ℝ :=
  (unitFee (9/4+δ)+1)*(2^(5/4+δ)+1)

def bill (δ : ℝ) (N R j : ℕ) : ℝ :=
  coefficient δ * (N * ((R:ℝ)*(logFactor N:ℝ)^2 + (j+1:ℝ)^(5/4+δ)))

def rate (δ : ℝ) (N R j : ℕ) : ℝ :=
  1000000000000000 * bill δ N R j

theorem fee_nn (e : 0 < δ) : 0 ≤ unitFee (9/4+δ) := unitFee_nn (by linarith)
theorem one_le (e : 0 < δ) : 1 ≤ coefficient δ := by
  unfold coefficient
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (fee_nn e))
    (le_add_of_nonneg_left (by positivity))

theorem nn (e : 0 < δ) (N R j : ℕ) : 0 ≤ bill δ N R j :=
  mul_nonneg (zero_le_one.trans (one_le e)) (by positivity)

theorem logs (N : ℕ) : 1 ≤ (logFactor N:ℝ) := Nat.one_le_cast.mpr (logFactor_pos N)

theorem log_scale (x : m ≤ k*N) : (logFactor m:ℝ) ≤ (k+1:ℝ)*logFactor N := by
  exact_mod_cast logFactor_scale x

theorem fixed_bound (e : 0 < δ) (N R j : ℕ) :
    (unitFee (9/4+δ)+1)*R*N*(logFactor N:ℝ)^2 ≤ bill δ N R j := by
  have v := fee_nn e
  calc
    _ = (unitFee (9/4+δ)+1)*(N*((R:ℝ)*(logFactor N:ℝ)^2)) := by ring
    _ ≤ bill δ N R j := by
      unfold bill coefficient
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_left (by positivity))
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem rectangle_bound (e : 0 < δ) (N R j : ℕ) :
    (R:ℝ)*N ≤ bill δ N R j := by
  have l := logs N
  have v := fee_nn e
  apply le_trans _ (fixed_bound e N R j)
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l))
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
    (le_add_of_nonneg_left v)) (by positivity)

theorem line_bound (e : 0 < δ) (N R j : ℕ) :
    (R:ℝ)*N*logFactor N ≤ bill δ N R j := by
  have l := logs N
  have v := fee_nn e
  apply le_trans _ (fixed_bound e N R j)
  have z := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity : 0 ≤ (R:ℝ))
    (le_add_of_nonneg_left v)) (Nat.cast_nonneg (α:=ℝ) N)
  exact mul_le_mul z (by nlinarith only [l]) (by positivity) (by positivity)

theorem area_bound (e : 0 < δ) (N R j : ℕ) :
    unitFee (9/4+δ)*R*N*logFactor N ≤ bill δ N R j := by
  have l := logs N
  have v := fee_nn e
  apply le_trans _ (fixed_bound e N R j)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity)) (by positivity))
    (by nlinarith only [l]) (by positivity) (by positivity)

theorem term_bound (e : 0 < δ) (N R j : ℕ) :
    unitFee (9/4+δ)*N*2^(5/4+δ)*(j+1:ℝ)^(5/4+δ) ≤ bill δ N R j := by
  have v := fee_nn e
  calc
    _ = (unitFee (9/4+δ)*2^(5/4+δ))*(N*(j+1:ℝ)^(5/4+δ)) := by ring
    _ ≤ bill δ N R j := by
      unfold bill coefficient
      exact mul_le_mul (mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (le_add_of_nonneg_right zero_le_one) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
        (by positivity) (by positivity)

theorem power_bound (e : 0 < δ) (u₀ : u ≤ 1+2*j) :
    excess ((9/4+δ)-1) u ≤ 2^(5/4+δ)*(j+1:ℝ)^(5/4+δ) := by
  rw [←Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),excess,
    show 9/4+δ-1 = 5/4+δ by ring]
  exact Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast (show u-1 ≤ 2*(j+1) by omega)) (by linarith)

end NR53.Recovery.Mid.Fir.Fast.Rates
